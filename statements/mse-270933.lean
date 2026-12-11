import Mathlib

/-!
# T(X) = X + 2 X^T is injective

The question asks for a proof that the linear map `T(X) = X + 2Xᵀ` on `n × n` matrices is injective.
Formalized here: injectivity over the reals.

Source: https://math.stackexchange.com/questions/270933
-/

namespace OMA.S_mse_270933

theorem main : ∀ n : ℕ, Function.Injective (fun X : Matrix (Fin n) (Fin n) ℝ => X + (2 : ℝ) • X.transpose) := by
  sorry

end OMA.S_mse_270933
