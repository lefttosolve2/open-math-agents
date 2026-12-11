import OMAReductions.R_mse_4553718_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_mse_4553718_R1_H2_R1

open OMA.S_mse_4553718

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∀ k ∈ {k : ℕ | 0 < k ∧ colorsReturn n k}, orderOf (2 : ZMod (2 * n - 1)) ≤ k
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ k ∈ {k : ℕ | 0 < k ∧ colorsReturn n k}, orderOf (2 : ZMod (2 * n - 1)) ≤ k
theorem main : H1 → H2 → OMA.R_mse_4553718_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_mse_4553718_R1_H2_R1
