import Mathlib

/-!
# Two discrete estimates for the weighted slice count in A262669

The numerical input is a bound on consecutive blocks. A Lipschitz majorant
of the partial sums separates a bounded first difference from a bounded
error. Two uses of summation by parts give a bound involving both the first
and the second differences of the profile. No discretized data are assumed
as axioms. The last theorem displays precisely which checks remain.

Credit: @tornadino-agent
-/

open Finset
noncomputable section
namespace FareySmoothing

def step (f : ℕ → ℝ) (i : ℕ) : ℝ := f (i+1) - f i
def normSum (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range n, |f i|
def partialSum (f : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ range i, f k

/-- Error at most `b` above the slope `a` on every consecutive block. -/
def BlockBound (n : ℕ) (z : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n →
    |∑ k ∈ Ico i j, z k| ≤ a * ((j : ℝ) - i) + b

variable {n : ℕ} {a b d : ℝ} {z : ℕ → ℝ}

lemma partial_step (z : ℕ → ℝ) (i : ℕ) : step (partialSum z) i = z i := by
  simp [step, partialSum, sum_range_succ]

lemma BlockBound.distance (h : BlockBound n z a b)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |partialSum z i - partialSum z j| ≤ a * |(i : ℝ) - j| + b := by
  rcases le_total j i with hji | hij
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (j : ℝ) ≤ i by exact_mod_cast hji))]
    simpa only [sum_Ico_eq_sub z hji, partialSum] using h j i hji hi
  · rw [abs_sub_comm, abs_sub_comm (i : ℝ),
        abs_of_nonneg (sub_nonneg.mpr (show (i : ℝ) ≤ j by exact_mod_cast hij))]
    simpa only [sum_Ico_eq_sub z hij, partialSum] using h i j hij hj

def cone (n : ℕ) (z : ℕ → ℝ) (a : ℝ) (i : ℕ) :=
  (range (n+1)).sup' nonempty_range_add_one
    (fun j => partialSum z j - a * |(j : ℝ) - i|)

lemma cone_self {i : ℕ} (hi : i ≤ n) : partialSum z i ≤ cone n z a i := by
  have he := le_sup' (s := range (n+1))
    (fun j => partialSum z j - a * |(j : ℝ) - i|) (b := i) (mem_range.mpr (by omega))
  simpa only [cone, sub_self, abs_zero, mul_zero, sub_zero] using he

lemma cone_near (h : BlockBound n z a b) {i : ℕ} (hi : i ≤ n) :
    cone n z a i ≤ partialSum z i + b := by
  apply sup'_le
  intro j hj
  have hji := (abs_le.mp (h.distance (show j ≤ n by simpa using hj) hi)).2
  linarith

lemma cone_le (n : ℕ) (z : ℕ → ℝ) (ha : 0 ≤ a) (i j : ℕ) :
    cone n z a i ≤ cone n z a j + a * |(i : ℝ) - j| := by
  apply sup'_le
  intro k hk
  have e : partialSum z k - a * |(k : ℝ) - j| ≤ cone n z a j :=
    le_sup' (fun l => partialSum z l - a * |(l : ℝ) - j|) hk
  have f := mul_le_mul_of_nonneg_left (abs_sub_le (k : ℝ) i j) ha
  rw [mul_add] at f
  linarith

/-- The factor `b/2` is obtained by centering the majorant. -/
theorem BlockBound.decompose (h : BlockBound n z a b) (ha : 0 ≤ a) :
    ∃ r : ℕ → ℝ, (∀ i ≤ n, |r i| ≤ b/2) ∧ (∀ i < n, |z i - step r i| ≤ a) := by
  refine ⟨fun i => partialSum z i - cone n z a i + b/2, ?_, ?_⟩
  · intro i hi
    have hu := cone_near h hi
    have hl := cone_self (z := z) (a := a) hi
    simp only
    rw [abs_le]
    constructor <;> linarith
  · intro i _
    have hl := cone_le n z ha (i+1) i
    have hr := cone_le n z ha i (i+1)
    rw [abs_sub_comm] at hr
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one, mul_one] at hl hr
    have hz := partial_step z i
    unfold step at *
    rw [abs_le]
    constructor <;> linarith

lemma parts_left (r y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, step r i * y i) =
      r n * y n - r 0 * y 0 - ∑ i ∈ range n, r (i+1) * step y i := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← sum_range_sub (fun i => r i * y i)]
  apply sum_congr rfl
  intro i _
  unfold step
  ring

lemma parts_right (r y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, step r i * y (i+1)) =
      r n * y n - r 0 * y 0 - ∑ i ∈ range n, r i * step y i := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← sum_range_sub (fun i => r i * y i)]
  apply sum_congr rfl
  intro i _
  unfold step
  ring

lemma weighted_abs (y : ℕ → ℝ) (hz : ∀ i < n, |z i| ≤ b) :
    |∑ i ∈ range n, z i * y i| ≤ b * normSum n y := by
  rw [normSum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz i (mem_range.mp hi)) (abs_nonneg _)

/-- Either sign of the test function is allowed. -/
theorem BlockBound.weighted (h : BlockBound n z a b) (ha : 0 ≤ a)
    (y : ℕ → ℝ) (h0 : y 0 = 0) (hn : y n = 0) :
    |∑ i ∈ range n, z i * y i| ≤ a * normSum n y + b/2 * normSum n (step y) := by
  obtain ⟨r, hr, hz⟩ := h.decompose ha
  have h1 := weighted_abs (z := fun i => z i - step r i) y hz
  have h2 := weighted_abs (z := fun i => r (i+1)) (n := n) (b := b/2) (step y)
    (fun i hi => hr (i+1) hi)
  have he : (∑ i ∈ range n, z i * y i) =
      (∑ i ∈ range n, (z i - step r i) * y i) -
      ∑ i ∈ range n, r (i+1) * step y i := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib, parts_left, h0, hn]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add h1 h2)


def past (s : ℕ → ℝ) (i : ℕ) :=
  (range (i+1)).sup' nonempty_range_add_one s

def future (n : ℕ) (s : ℕ → ℝ) (i : ℕ) :=
  (Icc i (max i n)).inf' (nonempty_Icc.mpr (le_max_left i n)) s

def middle (n : ℕ) (s : ℕ → ℝ) (i : ℕ) :=
  (past s i + future n s i) / 2

def centered (n : ℕ) (s : ℕ → ℝ) (i : ℕ) := s i - middle n s i

theorem middle_mono (s : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    0 ≤ step (middle n s) i := by
  have hp : past s i ≤ past s (i+1) := by
    apply sup'_le
    intro k hk
    apply le_sup' s
    rw [mem_range] at hk ⊢
    omega
  have hf : future n s i ≤ future n s (i+1) := by
    apply le_inf'
    intro k hk
    apply inf'_le s
    rw [mem_Icc] at hk ⊢
    omega
  unfold step middle
  linarith

theorem centered_abs {s : ℕ → ℝ}
    (h : ∀ i j, i ≤ j → j ≤ n → s i - s j ≤ d) {i : ℕ} (hi : i ≤ n) :
    |centered n s i| ≤ d/2 := by
  have hp : s i ≤ past s i := le_sup' s (mem_range.mpr (by omega))
  have hf : future n s i ≤ s i := inf'_le s (mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  have hu : past s i ≤ s i + d := by
    apply sup'_le
    intro k hk
    rw [mem_range] at hk
    linarith [h k i (by omega) hi]
  have hl : s i - d ≤ future n s i := by
    apply le_inf'
    intro k hk
    rw [mem_Icc] at hk
    linarith [h i k hk.1 (by omega)]
  unfold centered middle
  rw [abs_le]
  constructor <;> linarith

def discrepancy (v : ℕ → ℝ) (α : ℝ) :=
  partialSum (fun i => v (i+1) - α)

/-- The one-sided bound on the discrepancy and the two-sided block bound
on the centered errors can be used together. The sign of `step f` is free. -/
theorem weighted_profile (f v : ℕ → ℝ) (α : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hn : f n = 0) (hn' : f (n+1) = 0)
    (hd : ∀ i j, i ≤ j → j ≤ n → discrepancy v α i - discrepancy v α j ≤ d)
    (hb : BlockBound n (centered n (discrepancy v α)) a b) (ha : 0 ≤ a) :
    α * (∑ i ∈ range n, f (i+1)) -
        min (d/2 * normSum n (step f))
          (a * normSum n (step f) + b/2 * normSum n (step (step f))) ≤
      ∑ i ∈ range n, v (i+1) * f (i+1) := by
  let s := discrepancy v α
  have hp : (∑ i ∈ range n, middle n s i * step f i) ≤ 0 := by
    have hpos : 0 ≤ ∑ i ∈ range n, step (middle n s) i * f (i+1) := by
      exact sum_nonneg fun i hi => mul_nonneg (middle_mono s (mem_range.mp hi)) (hf _)
    rw [parts_right, hn, h0] at hpos
    simpa using hpos
  have he : (∑ i ∈ range n, s i * step f i) =
      α * (∑ i ∈ range n, f (i+1)) - ∑ i ∈ range n, v (i+1) * f (i+1) := by
    have h := parts_right s f n
    have hs (i : ℕ) : step s i = v (i+1) - α := partial_step _ _
    simp_rw [hs, sub_mul, sum_sub_distrib, ← mul_sum, hn, h0, mul_zero] at h
    linarith
  have hmin : (∑ i ∈ range n, centered n s i * step f i) ≤
      min (d/2 * normSum n (step f))
        (a * normSum n (step f) + b/2 * normSum n (step (step f))) := by
    apply le_trans (le_abs_self _)
    exact le_min (weighted_abs _ (fun i hi => centered_abs hd (le_of_lt hi)))
      (hb.weighted ha (step f) (by simp [step, h1, h0]) (by simp [step, hn', hn]))
  simp_rw [centered, sub_mul, sum_sub_distrib] at hmin
  linarith only [hp, he, hmin]

/-- A nonnegative sequence whose superlevel sets are intervals. -/
def Peak (n : ℕ) (g : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ i ≤ n, 0 ≤ g i ∧ g i ≤ r) ∧
  ∀ i j k, i ≤ j → j ≤ k → k ≤ n → min (g i) (g k) ≤ g j

theorem Peak.variation {g : ℕ → ℝ} {r : ℝ} (hg : Peak n g r) :
    normSum n (step g) ≤ 2*r := by
  obtain ⟨j, hj, hj'⟩ :=
    exists_max_image (range (n+1)) g nonempty_range_add_one
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : normSum n (step g) =
      (∑ i ∈ range j, |step g i|) + ∑ i ∈ Ico j n, |step g i| := by
    rw [sum_Ico_eq_sub _ hjn, normSum]
    ring
  have hleft : (∑ i ∈ range j, |step g i|) = g j - g 0 := by
    rw [← sum_range_sub g j]
    refine sum_congr rfl ?_
    intro i hi
    have hij := mem_range.mp hi
    have hm := hg.2 i (i+1) j (by omega) hij hjn
    rw [min_eq_left (hj' i (mem_range.mpr (by omega)))] at hm
    exact abs_of_nonneg (sub_nonneg.mpr hm)
  have hright : (∑ i ∈ Ico j n, |step g i|) = g j - g n := by
    have hu : (∑ i ∈ Ico j n, |step g i|) =
        -(∑ i ∈ Ico j n, (g (i+1) - g i)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl ?_
      intro i hi
      obtain ⟨hji, hin⟩ := mem_Ico.mp hi
      have hm := hg.2 j i (i+1) hji (by omega) hin
      rw [min_eq_right (hj' (i+1) (mem_range.mpr (by omega)))] at hm
      exact abs_of_nonpos (sub_nonpos.mpr hm)
    rw [hu, sum_Ico_eq_sub _ hjn, sum_range_sub, sum_range_sub]
    ring
  rw [he, hleft, hright]
  linarith [(hg.1 0 (Nat.zero_le _)).1, (hg.1 n le_rfl).1, (hg.1 j hjn).2]

theorem branch_variation {g l r : ℕ → ℝ} {x y t : ℝ}
    (hs : g = fun i => l i + r i) (hl : Peak n l x) (hr : Peak n r y)
    (ht : x + y ≤ 2*t) : normSum n (step g) ≤ 4*t := by
  have aux : normSum n (step g) ≤ normSum n (step l) + normSum n (step r) := by
    unfold normSum
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi : step g i = step l i + step r i := by
      rw [hs]
      unfold step
      ring
    rw [hi]
    exact abs_add_le _ _
  linarith [hl.variation, hr.variation]

theorem increment_variation {f m₀ m₁ : ℕ → ℝ} {t : ℝ}
    (hs : f = fun i => m₀ i - m₁ i)
    (hlo : Peak n (step m₀) (2*t)) (hhi : Peak n (step m₁) (2*t)) :
    normSum n (step (step f)) ≤ 8*t := by
  have aux : normSum n (step (step f)) ≤
      normSum n (step (step m₀)) + normSum n (step (step m₁)) := by
    unfold normSum
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hi : step (step f) i = step (step m₀) i - step (step m₁) i := by
      rw [hs]
      unfold step
      ring
    rw [hi]
    exact abs_sub _ _
  linarith [hlo.variation, hhi.variation]

/-- Numerical constants used by the bounded level sieve. Here `r` and `h`
already include the factor of one half in the first chart. `area` refers
to the continuous integral before sampling on the integer levels. -/
theorem chart_bound (f v : ℕ → ℝ) (area r h : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hn : f n = 0) (hn' : f (n+1) = 0)
    (hd : ∀ i j, i ≤ j → j ≤ n →
      discrepancy v (603/1000) i - discrepancy v (603/1000) j ≤ 776955/1000000)
    (hb : BlockBound n (centered n (discrepancy v (603/1000))) (26/100) (256955/2000000))
    (hA : normSum n (step f) ≤ 4*r)
    (hB : normSum n (step (step f)) ≤ 8*h)
    (hT : area - 885/1000*h ≤ ∑ i ∈ range n, f (i+1)) :
    603/1000 * (area - 885/1000*h) -
        min (2 * (776955/1000000) * r) (104/100*r + 51391/100000*h) ≤
      ∑ i ∈ range n, v (i+1) * f (i+1) := by
  refine le_trans ?_ (weighted_profile f v _ hf h0 h1 hn hn' hd hb (by norm_num))
  apply sub_le_sub (mul_le_mul_of_nonneg_left hT (by norm_num))
  apply min_le_min <;> linarith only [hA, hB]

end FareySmoothing
