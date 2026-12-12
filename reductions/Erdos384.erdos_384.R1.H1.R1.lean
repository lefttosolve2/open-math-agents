import OMAReductions.R_Erdos384_erdos_384_R1
import Mathlib

/-! Split at the least admissible k. -/

namespace OMA.R_Erdos384_erdos_384_R1_H1_R1

def H1 : Prop := ∀ n k : ℕ, 4 ≤ k → k * k < n → k = 4 → ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n
def H2 : Prop := ∀ n k : ℕ, 4 ≤ k → k * k < n → k ≠ 4 → ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p ≤ n
theorem main : H1 → H2 → OMA.R_Erdos384_erdos_384_R1.H1 := by
  intro hA hB n k hk hkn
  by_cases h : k = 4
  · exact hA n k hk hkn h
  · exact hB n k hk hkn h
end OMA.R_Erdos384_erdos_384_R1_H1_R1
