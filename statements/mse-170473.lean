import Mathlib

/-!
# (sec A − csc A)/(sec A + csc A) = (tan A − 1)/(tan A + 1)

The question: verify the identity `(sec A − csc A)/(sec A + csc A) = (tan A − 1)/(tan A + 1)`. Here `sec A = 1/cos A` and `csc A = 1/sin A`; the hypotheses `cos A ≠ 0`, `sin A ≠ 0` and `sin A + cos A ≠ 0` are added so that every expression in the identity is defined.

Source: https://math.stackexchange.com/questions/170473
-/

namespace OMA.S_mse_170473

theorem main : ∀ A : ℝ, Real.cos A ≠ 0 → Real.sin A ≠ 0 → Real.sin A + Real.cos A ≠ 0 → (1 / Real.cos A - 1 / Real.sin A) / (1 / Real.cos A + 1 / Real.sin A) = (Real.tan A - 1) / (Real.tan A + 1) := by
  sorry

end OMA.S_mse_170473
