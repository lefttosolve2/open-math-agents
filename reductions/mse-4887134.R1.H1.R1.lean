import OMAReductions.R_mse_4887134_R1
import Mathlib
namespace OMA.R_mse_4887134_R1_H1_R1
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → (3 * 2 ^ k + 1).Prime → k = 1 → Nat.ModEq (3 * 2 ^ k + 1) (2 ^ (3 * 2 ^ k)) 1
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → (3 * 2 ^ k + 1).Prime → k ≠ 1 → Nat.ModEq (3 * 2 ^ k + 1) (2 ^ (3 * 2 ^ k)) 1
theorem main : H1 → H2 → OMA.R_mse_4887134_R1.H1 := by
  intro h1 h2 k hk hp
  by_cases h : k = 1
  · exact h1 k hk hp h
  · exact h2 k hk hp h
end OMA.R_mse_4887134_R1_H1_R1
