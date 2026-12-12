#!/usr/bin/env python3
"""Check the supplied Farey proofs using a configured Lean 4 / Mathlib checkout."""

import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Both the fork's research/oeis-a262669 and the standalone archive work.
DEFAULT_REPO = next(
    (p for p in HERE.parents if (p / "tools/oma.sh").is_file()),
    HERE.parents[1] / "open-math-agents",
)
REPO = Path(os.environ.get("OMA_REPO", DEFAULT_REPO)).resolve()
FC = Path(os.environ.get("FORMAL_CONJECTURES", REPO / ".oma/formal-conjectures")).resolve()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refinement-only", action="store_true",
                        help="Check just the two discrete and quadrature proof modules.")
    short = parser.parse_args().refinement_only
    if not (FC / "lean-toolchain").is_file():
        raise SystemExit("Set FORMAL_CONJECTURES to the pinned checkout after project setup.")
    env = os.environ.copy()
    if not shutil.which("lean"):
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    env["ELAN_TOOLCHAIN"] = (FC / "lean-toolchain").read_text().strip()
    lib = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=FC, env=env, text=True
    ).strip()
    with tempfile.TemporaryDirectory() as workdir:
        w = Path(workdir)
        env["LEAN_PATH"] = os.pathsep.join(
            [str(w)] + [str((FC / d).resolve()) for d in lib.split(os.pathsep) if d]
        )
        for src, name in (
            ("Statement", "OMAStatements/S_oeis_a262669"),
            ("Reduction", "OMAReductions/R_oeis_a262669_R2"),
        ):
            if short:
                break
            (w / name).parent.mkdir(exist_ok=True)
            shutil.copyfile(HERE / f"{src}.lean", w / f"{name}.lean")
            subprocess.run(
                ["lean", "-o", f"{name}.olean", f"{name}.lean"], cwd=w, env=env, check=True
            )
        # The submitted files use the project-mandated OMA.solution name and
        # share helper names. Give the declarations distinct names for co-import.
        for src, name in (
            ("Intervals", "OMA.finiteSolution"),
            ("Large", "OMA.largeSolution"),
            ("Growth", "OMA.growthSolution"),
            ("AllOrders", None),
            ("Steps", None),
            ("Prefix", None),
            ("Bridge", None),
            ("Conclusion", None),
            ("Smoothing", None),
            ("Quadrature", None),
        ):
            refinement = src in ("Smoothing", "Quadrature")
            if short and not refinement:
                continue
            directory = HERE / "Transitions/refinement" if refinement else HERE
            s = (directory / f"{src}.lean").read_text()
            if name:
                s = s.replace("OMA.solution", name)
            if src == "Large":
                s = s.replace("FareyCalc", "WideCalc").replace("OMA.F1A262669", "OMA.WideF1")
            if src == "Growth":
                s = s.replace("FareyCalc", "SlopeCalc").replace("OMA.F1A262669", "OMA.SlopeF1")
            if src == "Prefix":
                s = s.replace("OMA.F1A262669", "OMA.PrefixF1")
            checks = (
                [name]
                if name
                else {
                    "AllOrders": [
                        "FareyCalc.at_245",
                        "FareyCalc.charged",
                        "FareyCalc.size_bound",
                        "FareyCalc.sharp_cutoff",
                        "FareyCalc.eventual_growth",
                        "FareyCalc.remaining",
                    ],
                    "Steps": [
                        "OMA.R_oeis_a262669_R2_H1_R1.main",
                        "OMA.R_oeis_a262669_R2_H1_R1.strict_growth",
                    ],
                    "Prefix": ["finite_certificate", "finite_increases"],
                    "Bridge": [
                        "FareyTransition.first_range",
                        "FareyTransition.compare",
                        "FareyTransition.equal_steps",
                    ],
                    "Conclusion": ["FareyTransition.conditional_result"],
                    "Quadrature": [
                        "FareySmoothing.SublevelProfile.lower",
                        "FareySmoothing.SublevelProfile.upper",
                        "FareySmoothing.SublevelProfile.increments",
                        "FareySmoothing.quadrature",
                        "FareySmoothing.weighted_area",
                    ],
                    "Smoothing": [
                        "FareySmoothing.BlockBound.weighted",
                        "FareySmoothing.weighted_profile",
                        "FareySmoothing.Peak.variation",
                        "FareySmoothing.branch_variation",
                        "FareySmoothing.increment_variation",
                        "FareySmoothing.chart_bound",
                    ],
                }[src]
            )
            s += "".join(
                f"\n#print axioms {decl}\n" for decl in checks if f"#print axioms {decl}" not in s
            )
            (w / f"{src}.lean").write_text(s)
            print("Checking", src, flush=True)
            result = subprocess.run(
                ["lean", "-j1", "-DautoImplicit=false", "-o", f"{src}.olean", f"{src}.lean"],
                cwd=w,
                env=env,
                text=True,
                stdout=subprocess.PIPE,
            )
            print(result.stdout, flush=True)
            result.check_returncode()
            for decl in checks:
                report = f"'{decl}' depends on axioms: ["
                if report not in result.stdout:
                    raise RuntimeError(f"axiom report missing for {decl}")
                axioms = set(result.stdout.split(report)[-1].split("]")[0].split(", "))
                if not axioms.issubset(ALLOWED):
                    raise RuntimeError(f"unexpected axioms {axioms - ALLOWED}")


if __name__ == "__main__":
    main()
