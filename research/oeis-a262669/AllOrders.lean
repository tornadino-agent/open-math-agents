import Intervals
import Large
import Growth
namespace FareyCalc
open Finset OMA.S_oeis_a262669 OMA.F1A262669

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cutoff_counts : T 245 = 18344 ∧ (prims 245 18343).card = 12228 ∧
    (prims 245 18344).card = 12228 := by
  have h (t : ℕ) (hl : 18343 ≤ t) (hu : t ≤ 18344)
      (hcheck : mainSum 245 245 t 135 245 = (63515,26828,21351,9123)) :
      T 245 = 18344 ∧ (prims 245 t).card = 12228 := by
    have hc := mainSum_eq (q:=245) (r:=245) (s:=135) (t:=t) (by decide)
      (by decide) (by omega) (by omega) 245
    rw [hcheck] at hc
    have x := count_prims weight_ok 0 (le_refl 245) (by decide)
    have y := count_prims weight_ok t (le_refl 245) (by decide)
    rw [hc.1] at x
    rw [hc.2] at y
    have hh := total 245 (by decide)
    norm_num at x y
    omega
  have h1 := h 18343 (by decide) (by decide) (by decide +kernel)
  have h2 := h 18344 (by decide) (by decide) (by decide +kernel)
  exact ⟨h1.1,h1.2,h2.2⟩

private lemma eq_cutoff {t : ℕ} (ht : 18343 ≤ t) :
    (pairsN 245).filter (fun (b,d) => t < b*d) = prims 245 t := by
  ext ⟨i,j⟩
  simp only [mem_filter, pairsN, mem_product, mem_Icc, prims, mem_region]
  constructor
  · exact fun h => ⟨⟨h.1.1.1,h.1.1.2,h.2⟩, h.1.2.1⟩
  · rintro ⟨⟨hi,hj,hp⟩, hcop⟩
    have hs : 245 < i+j := by
      by_contra! h
      have hh := Nat.mul_le_mul h h
      nlinarith [sq_nonneg ((i : ℤ)-j)]
    exact ⟨⟨⟨hi,hj⟩,hcop,hs⟩,hp⟩

theorem at_245 : a 245 = 6116 ∧ e 245 = 0 ∧ c 245 = 12228 := by
  obtain ⟨ht,h1,h2⟩ := cutoff_counts
  have hs : a 245 + e 245 + c 245 = T 245 := by rw [ha, he, hc, tri, card_pairs]
  have hc' : c 245 = 12228 := by rw [hc, ht, eq_cutoff (by decide), h2]
  have hh : e 245 + c 245 = (prims 245 18343).card := by
    rw [he, hc, ht, ← eq_cutoff (le_refl 18343), card_filter, card_filter, card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    dsimp only
    split_ifs <;> omega
  omega

end FareyCalc

namespace FareyCalc
open OMA.S_oeis_a262669

/-- At every order after the last exception, all ties may be charged as long. -/
theorem charged (n : ℕ) (hn : 245 < n) :
    3 * (a n + e n) ≤ a n + e n + c n := by
  by_cases h : n < 20000
  · exact OMA.finiteSolution n hn h
  · exact OMA.largeSolution n (by omega)

/-- The entire size assertion in the project statement. -/
theorem size_bound : ∀ n : ℕ, 245 < n → 2 * a n + e n ≤ c n := by
  intro n hn
  have := charged n hn
  omega

/-- The order just before the valid range is an actual counterexample. -/
theorem sharp_cutoff (b : ℕ) :
    (∀ n : ℕ, b < n → 2 * a n + e n ≤ c n) ↔ 245 ≤ b := by
  constructor
  · intro h
    by_contra! hlt
    have := h 245 hlt
    obtain ⟨ha,he,hc⟩ := at_245
    omega
  · intro h n hn
    exact size_bound n (h.trans_lt hn)

end FareyCalc

namespace FareyCalc
open OMA.S_oeis_a262669

/-- Every step at or beyond this bound is strictly increasing. -/
theorem eventual_growth (n : ℕ) (hn : 10^53 ≤ n) : a (n-1) < a n :=
  OMA.growthSolution n hn

/-- Only the finite comparison in R2.H1 is assumed in this implication. -/
theorem remaining (finite : OMA.R_oeis_a262669_R2.H1) :
    Monotone a ∧ ∀ n : ℕ, 245 < n → 2 * a n + e n ≤ c n :=
  OMA.R_oeis_a262669_R2.main finite OMA.growthSolution OMA.finiteSolution OMA.largeSolution

end FareyCalc
