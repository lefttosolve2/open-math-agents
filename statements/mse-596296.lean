import Mathlib

/-!
# The sequence 1 + (-1)^n is not Cauchy

The question asks whether `(1 + (-1)^n)` is a Cauchy sequence. It is not.
Formalized here: `¬ CauchySeq (fun n => 1 + (-1)^n)` in the reals.

Source: https://math.stackexchange.com/questions/596296
-/

namespace OMA.S_mse_596296

theorem main : ¬ CauchySeq (fun n : ℕ => (1 : ℝ) + (-1) ^ n) := by
  sorry

end OMA.S_mse_596296
