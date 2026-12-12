import Smoothing

/-!
# Sampling a concave sublevel length

A function vanishes up to `m`, is concave and nondecreasing from `m`
onwards, and grows at most like `r * √t` in its first unit. The
integral minus the trapezoid sum lies between `-0.1925*r` and `r/4`.

The proof of the upper bound uses half a cell at the start, then the
remainder up to the right of the first sample, then centered unit cells.
The lower bound only loses in the first cell. The application subtracts
two such functions, so the common right endpoint cancels.

Credit: @tornadino-agent
-/

open Finset MeasureTheory
noncomputable section
namespace FareySmoothing

structure SublevelProfile (f : ℝ → ℝ) (m r : ℝ) : Prop where
  cont : Continuous f
  mono : Monotone f
  initial : ∀ x ≤ m, f x = 0
  concave : ConcaveOn ℝ (Set.Ici m) f
  growth : ∀ t, 0 ≤ t → t ≤ 1 → f (m+t) ≤ r * Real.sqrt t

namespace SublevelProfile

variable {m r x y u : ℝ} {f : ℝ → ℝ} (p : SublevelProfile f m r)

include p

theorem interpolate (hx : m ≤ x) (hy : m ≤ y) (hu : 0 ≤ u) (hv : u ≤ 1) :
    (1-u) * f x + u * f y ≤ f ((1-u)*x+u*y) := by
  simpa only [smul_eq_mul] using
    p.concave.2 hx hy (sub_nonneg.mpr hv) hu (by ring : 1 - u + u = 1)

/-- Reflection through the midpoint improves the sum at the two endpoints. -/
theorem chord (hx : m ≤ x) (hu : x ≤ u) (hv : u ≤ y) :
    f x + f y ≤ f u + f (x+y-u) := by
  rcases (hu.trans hv).eq_or_lt with he | h
  · have eu : u = x := le_antisymm (hv.trans_eq he.symm) hu
    rw [eu, add_sub_cancel_left]
  let t := (u-x)/(y-x)
  have hp := sub_pos.mpr h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hp.le
  have hk : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have ha := p.interpolate hx (hx.trans h.le) ht hk
  have hb := p.interpolate (hx.trans h.le) hx ht hk
  have he : t * (y-x) = u-x := div_mul_cancel₀ _ hp.ne'
  rw [show (1-t)*x+t*y = u by linarith] at ha
  rw [show (1-t)*y+t*x = x+y-u by linarith] at hb
  linarith

theorem midpoint (hx : m ≤ x) (hu : x ≤ u) (hv : u ≤ y) :
    f u + f (x+y-u) ≤ 2*f ((x+y)/2) := by
  have he := p.interpolate (hx.trans hu) (by linarith : m ≤ x+y-u) (u := 1/2)
    (by norm_num) (by norm_num)
  rw [show (1-1/2:ℝ)*u+1/2*(x+y-u) = (x+y)/2 by ring] at he
  linarith

theorem integral_bounds (hx : m ≤ x) (hxy : x ≤ y) :
    (y-x) * (f x + f y) / 2 ≤ (∫ t in x..y, f t) ∧
    (∫ t in x..y, f t) ≤ (y-x) * f ((x+y)/2) := by
  let g (t : ℝ) := f t + f (x+y-t)
  have hr : Continuous (fun t => f (x+y-t)) := p.cont.comp (by fun_prop)
  have hg : Continuous g := p.cont.add hr
  have he : (∫ t in x..y, g t) = 2 * ∫ t in x..y, f t := by
    unfold g
    rw [intervalIntegral.integral_add (p.cont.intervalIntegrable _ _)
      (hr.intervalIntegrable _ _), intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right, add_sub_cancel_left, two_mul]
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) hxy
      (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      (fun t ht => p.chord hx ht.1 ht.2)
    rw [he, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  · have h := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun t ht => p.midpoint hx ht.1 ht.2)
    rw [he, intervalIntegral.integral_const, smul_eq_mul] at h
    linarith

theorem split (x y : ℝ) : (∫ t in (0:ℝ)..y, f t) =
    (∫ t in (0:ℝ)..x, f t) + ∫ t in x..y, f t :=
  (intervalIntegral.integral_add_adjacent_intervals
    (p.cont.intervalIntegrable _ _) (p.cont.intervalIntegrable _ _)).symm

theorem start (hm : 0 ≤ m) : (∫ t in (0:ℝ)..m, f t) = 0 := by
  have he : (∫ t in (0:ℝ)..m, f t) = ∫ _ in (0:ℝ)..m, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hm]
    exact fun t ht => p.initial t ht.2
  simp [he]

omit p in
lemma coefficient (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u * Real.sqrt (1-u) / 2 ≤ 1925/10000 := by
  have hs : (u * Real.sqrt (1-u) / 2)^2 ≤ 1/27 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hu')]
    nlinarith [mul_nonneg (sq_nonneg (3*u - 2)) (show 0 ≤ 3*u+1 by linarith)]
  nlinarith

theorem r_nonneg : 0 ≤ r := by
  have ha := p.mono (show m ≤ m+1 by linarith)
  rw [p.initial _ le_rfl] at ha
  have he := p.growth 1 zero_le_one le_rfl
  simpa using ha.trans he

/-- At the left edge, the length of the partial cell is `x-m`. -/
theorem first_lower (hm : 0 ≤ m) (hx : m ≤ x) (hk : x ≤ m+1) :
    f x / 2 - 1925/10000*r ≤ ∫ t in (0:ℝ)..x, f t := by
  have ht := (p.integral_bounds le_rfl hx).1
  rw [p.split m, p.start hm, zero_add]
  rw [p.initial _ le_rfl, zero_add] at ht
  have hv := p.growth (x-m) (by linarith) (by linarith)
  rw [add_sub_cancel] at hv
  have he := coefficient (u := 1-(x-m)) (by linarith) (by linarith)
  rw [sub_sub_cancel] at he
  have hh := mul_le_mul_of_nonneg_right he p.r_nonneg
  have hb := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-(x-m) by linarith)
  linarith only [ht, hh, hb]

/-- On the remainder after the leading half cell, the interval has length
`w = x - m`. Its midpoint has distance `(1+w)/2` from `m`, so weighting
the midpoint value by `w` costs at most the value at `x`. -/
theorem first_upper (hm : 0 ≤ m) (hx : m ≤ x) (hk : x ≤ m+1) :
    (∫ t in (0:ℝ)..x+1/2, f t) ≤ f x + r/4 := by
  have ha := (p.integral_bounds le_rfl (show m ≤ m+1/2 by linarith)).2
  rw [show (m+(m+1/2))/2 = m+1/4 by ring, add_sub_cancel_left] at ha
  have hb := p.growth (1/4) (by norm_num) (by norm_num)
  rw [show Real.sqrt (1/4) = 1/2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos
    (by norm_num)).mpr (by norm_num)] at hb
  let c := (m+1/2+(x+1/2))/2
  have hc : m ≤ c := by unfold c; linarith
  have hd := p.interpolate (le_refl m) hc (u := x-m) (by linarith) (by linarith)
  rw [p.initial _ le_rfl, mul_zero, zero_add] at hd
  have he := hd.trans (p.mono (show (1-(x-m))*m+(x-m)*c ≤ x by
    unfold c
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hk)]))
  have hg := (p.integral_bounds (show m ≤ m+1/2 by linarith)
    (show m+1/2 ≤ x+1/2 by linarith)).2
  rw [add_sub_add_right_eq_sub] at hg
  rw [p.split (m+1/2), p.split m (m+1/2), p.start hm]
  unfold c at he
  linarith only [ha, hb, he, hg]

variable {n k : ℕ}

theorem early_sum (hk : (k : ℝ) ≤ m+1) :
    ∑ i ∈ range k, f i = 0 := by
  refine sum_eq_zero fun i hi => p.initial _ ?_
  have hi' : (i : ℝ)+1 ≤ k := by exact_mod_cast mem_range.mp hi
  linarith

theorem lower (hm : 0 ≤ m) (hx : m ≤ k) (hk : (k : ℝ) ≤ m+1)
    (hn : k ≤ n) :
    (∑ i ∈ range n, f i) + f n / 2 - 1925/10000*r ≤ ∫ t in (0:ℝ)..n, f t := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [p.early_sum hk, zero_add]
    exact p.first_lower hm hx hk
  | succ n h ih =>
    have hu := (p.integral_bounds (hx.trans (Nat.cast_le.mpr h))
      (show (n:ℝ) ≤ n+1 by linarith)).1
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, p.split n]
    rw [add_sub_cancel_left] at hu
    linarith only [ih, hu]

theorem half_upper (hm : 0 ≤ m) (hx : m ≤ k) (hk : (k : ℝ) ≤ m+1)
    (hn : k ≤ n) :
    (∫ t in (0:ℝ)..(n:ℝ)+1/2, f t) ≤ (∑ i ∈ range n, f i) + f n + r/4 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [p.early_sum hk, zero_add]
    exact p.first_upper hm hx hk
  | succ n h ih =>
    have hu := (p.integral_bounds (show m ≤ (n:ℝ)+1/2 by
      linarith [hx.trans (Nat.cast_le.mpr h)])
        (show (n:ℝ)+1/2 ≤ n+1+1/2 by linarith)).2
    rw [show (n:ℝ)+1+1/2-(n+1/2) = 1 by ring,
        show ((n:ℝ)+1/2+(n+1+1/2))/2 = n+1 by ring] at hu
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, p.split ((n:ℝ)+1/2)]
    linarith only [ih, hu]

theorem upper (hm : 0 ≤ m) (hx : m ≤ k) (hk : (k : ℝ) ≤ m+1)
    (hn : k ≤ n) :
    (∫ t in (0:ℝ)..n, f t) ≤ (∑ i ∈ range n, f i) + f n / 2 + r/4 := by
  have he := p.half_upper hm hx hk hn
  rw [p.split n] at he
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (show (n:ℝ) ≤ n+1/2 by linarith) (continuous_const.intervalIntegrable _ _)
    (p.cont.intervalIntegrable _ _) (fun t ht => p.mono ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hh
  linarith only [he, hh]

/-- The unit increments vanish before the first active cell. After
that cell, concavity makes them nonincreasing. -/
theorem increments (n : ℕ) : Peak n (step fun i => f i) r := by
  have smp (i : ℕ) : step (fun i : ℕ => f i) i = f (i+1) - f i := by
    simp [step]
  have pos (i : ℕ) : 0 ≤ step (fun i : ℕ => f i) i := by
    rw [smp]
    exact sub_nonneg.mpr (p.mono (by linarith))
  constructor
  · intro i _
    refine ⟨pos i, ?_⟩
    rw [smp]
    have hu := p.growth 1 zero_le_one le_rfl
    simp only [Real.sqrt_one, mul_one] at hu
    rcases le_total (i:ℝ) m with h | h
    · rw [p.initial _ h, sub_zero]
      exact (p.mono (by linarith : (i:ℝ)+1 ≤ m+1)).trans hu
    · have he := p.chord (le_refl m) h (show (i:ℝ) ≤ i+1 by linarith)
      rw [p.initial _ le_rfl, show m+(i+1)-i = m+1 by ring] at he
      linarith only [hu, he]
  · intro i j k hij hjk _
    rcases hij.eq_or_lt with rfl | hij
    · exact min_le_left _ _
    by_cases h : (i:ℝ)+1 ≤ m
    · apply (min_le_left _ _).trans
      rw [smp, p.initial _ h, p.initial _ (by linarith : (i:ℝ) ≤ m), sub_self]
      exact pos j
    apply (min_le_right _ _).trans
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hv : (j:ℝ) ≤ k := by exact_mod_cast hjk
    have he := p.chord (by linarith : m ≤ j) hv (show (k:ℝ) ≤ k+1 by linarith)
    rw [show (j:ℝ)+(k+1)-k = j+1 by ring] at he
    rw [smp, smp]
    linarith only [he]

end SublevelProfile

variable {n : ℕ} {f g : ℝ → ℝ} {a b h : ℝ}

def slice (f g : ℝ → ℝ) (i : ℕ) := f i - g i

theorem quadrature (p : SublevelProfile f a (2*h)) (q : SublevelProfile g b (2*h))
    (ha : 0 ≤ a ∧ a ≤ n) (hb : 0 ≤ b ∧ b ≤ n) (hn : f n = g n) :
    (∫ t in (0:ℝ)..n, f t - g t) - 885/1000*h ≤ ∑ i ∈ range n, slice f g (i+1) := by
  have hu := p.upper ha.1 (Nat.le_ceil a) (Nat.ceil_lt_add_one ha.1).le
    (Nat.ceil_le.mpr ha.2)
  have hl := q.lower hb.1 (Nat.le_ceil b) (Nat.ceil_lt_add_one hb.1).le
    (Nat.ceil_le.mpr hb.2)
  have he := sum_range_sub (slice f g) n
  rw [sum_sub_distrib] at he
  have hi : slice f g 0 = 0 := by
    simp only [slice, Nat.cast_zero, p.initial _ ha.1, q.initial _ hb.1, sub_self]
  have hj : slice f g n = 0 := sub_eq_zero.mpr hn
  have he' : (∑ i ∈ range n, slice f g i) = (∑ i ∈ range n, f i) - ∑ i ∈ range n, g i := by
    simp only [slice, sum_sub_distrib]
  rw [hi, hj, sub_zero, sub_eq_zero, he'] at he
  rw [intervalIntegral.integral_sub (p.cont.intervalIntegrable _ _)
    (q.cont.intervalIntegrable _ _), he]
  linarith only [hu, hl, hn]

/-- A direct form of the weighted estimate for the analytic charts.
The two inputs to the slice give the sublevel lengths on its two edges.
The two inputs `l` and `r` represent the clipped left and right branches. -/
theorem weighted_area (v l r : ℕ → ℝ) (x y t : ℝ)
    (p : SublevelProfile f a (2*h)) (q : SublevelProfile g b (2*h))
    (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n)
    (ht : ∀ i : ℕ, n ≤ i → f i = g i)
    (hs : slice f g = fun i => l i + r i) (hl : Peak n l x) (hr : Peak n r y)
    (hm : x + y ≤ 2*t)
    (hd : ∀ i j, i ≤ j → j ≤ n →
      discrepancy v (603/1000) i - discrepancy v (603/1000) j ≤ 776955/1000000)
    (hc : BlockBound n (centered n (discrepancy v (603/1000))) (26/100) (256955/2000000)) :
    603/1000 * ((∫ u in (0:ℝ)..n, f u - g u) - 885/1000*h) -
        min (2 * (776955/1000000) * t) (104/100*t + 51391/100000*h) ≤
      ∑ i ∈ range n, v (i+1) * slice f g (i+1) := by
  have ha' := zero_le_one.trans ha.1
  have hb' := zero_le_one.trans hb.1
  refine chart_bound (slice f g) v _ _ _ ?_ ?_ ?_ ?_ ?_ hd hc
    (branch_variation hs hl hr hm) (increment_variation rfl (p.increments n) (q.increments n))
    (quadrature p q ⟨ha', ha.2⟩ ⟨hb', hb.2⟩ (ht _ le_rfl))
  · intro i
    by_cases hi : i ≤ n
    · rw [hs]
      exact add_nonneg (hl.1 i hi).1 (hr.1 i hi).1
    · exact le_of_eq (sub_eq_zero.mpr (ht i (le_of_not_ge hi))).symm
  · simp only [slice, Nat.cast_zero, p.initial _ ha', q.initial _ hb', sub_self]
  · simp only [slice, Nat.cast_one, p.initial _ ha.1, q.initial _ hb.1, sub_self]
  · exact sub_eq_zero.mpr (ht n le_rfl)
  · exact sub_eq_zero.mpr (ht _ (by omega))

end FareySmoothing
