import OMAReductions.R_mse_3271457_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_mse_3271457_R1_H1_R1

open OMA.S_mse_3271457
open scoped BigOperators

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ((primePowerSum n).Prime ↔ n = 2 ∨ n = 4 ∨ n = 24)
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ((primePowerSum n).Prime ↔ n = 2 ∨ n = 4 ∨ n = 24)
theorem main : H1 → H2 → OMA.R_mse_3271457_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_mse_3271457_R1_H1_R1
