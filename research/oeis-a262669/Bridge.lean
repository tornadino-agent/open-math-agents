import Prefix
import Steps

namespace FareyTransition
open OMA.S_oeis_a262669 OMA.R_oeis_a262669_R2_H1_R1

/-- All the arithmetic on the initial range is kernel-checked. -/
theorem first_range : H1 := fun n hn hu => (finite_certificate n hn hu).1

/-- Exact dependency of the remaining R2 comparison on the two lattice estimates. -/
theorem compare (thin : H2) (wide : H3) : OMA.R_oeis_a262669_R2.H1 :=
  OMA.R_oeis_a262669_R2_H1_R1.main first_range thin wide

theorem equal_steps (thin : H2) (wide : H3)
    (tail : OMA.R_oeis_a262669_R2.H2) (n : ℕ) :
    a n = a (n+1) ↔ n ∈ ({0,1,3,4,8,12,17,23,41,59} : Finset ℕ) := by
  by_cases hn : n+1 ≤ 160000
  · have hh := (finite_certificate (n+1) (by omega) hn).2
    simpa [Fast.flat] using hh
  have hh : a n < a (n+1) := by
    by_cases h : n+1 < 10^53
    · simpa using strict_growth thin wide (n+1) (by omega) h
    · simpa using tail (n+1) (le_of_not_gt h)
  exact iff_of_false hh.ne (by simp; omega)

end FareyTransition
