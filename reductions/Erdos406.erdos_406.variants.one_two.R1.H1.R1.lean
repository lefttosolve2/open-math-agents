import OMAReductions.R_Erdos406_erdos_406_variants_one_two_R1
import Mathlib

/-! Split at the least k above 15. -/

namespace OMA.R_Erdos406_erdos_406_variants_one_two_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 15 < k → k ≤ 1000 → k = 16 → ¬ Nat.digits 3 (2 ^ k) ⊆ [1, 2]
def H2 : Prop := ∀ k : ℕ, 15 < k → k ≤ 1000 → k ≠ 16 → ¬ Nat.digits 3 (2 ^ k) ⊆ [1, 2]
theorem main : H1 → H2 → OMA.R_Erdos406_erdos_406_variants_one_two_R1.H1 := by
  intro hA hB k h15 h1000
  by_cases h : k = 16
  · exact hA k h15 h1000 h
  · exact hB k h15 h1000 h
end OMA.R_Erdos406_erdos_406_variants_one_two_R1_H1_R1
