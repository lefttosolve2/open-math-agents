import Mathlib

/-!
# phi^n + phi'^n is an integer

The question asks to prove that `φⁿ + φ'ⁿ` is an integer for `n ∈ ℕ`, where `φ = (1+√5)/2` and `φ' = (1-√5)/2`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/505414
-/

namespace OMA.S_mse_505414

theorem main : ∀ n : ℕ, ∃ m : ℤ, ((1 + Real.sqrt 5) / 2) ^ n + ((1 - Real.sqrt 5) / 2) ^ n = m := by
  sorry

end OMA.S_mse_505414
