import AllOrders
import Bridge

namespace FareyTransition
open OMA.S_oeis_a262669 OMA.R_oeis_a262669_R2_H1_R1

/-- The two remaining strip counts are hypotheses, with a
separate mathematical proof and arithmetic verification. -/
theorem conditional_result (thin : H2) (wide : H3) :
    (Monotone a ∧ ∀ n : ℕ, 245 < n → 2 * a n + e n ≤ c n) ∧
    (∀ n : ℕ, a n = a (n+1) ↔ n ∈ ({0,1,3,4,8,12,17,23,41,59} : Finset ℕ)) :=
  ⟨FareyCalc.remaining (compare thin wide), equal_steps thin wide OMA.growthSolution⟩

end FareyTransition
