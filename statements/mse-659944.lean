import Mathlib

/-!
# phi' = phi and phi(0) = 0 imply phi = 0

The question asks to prove that if `φ'(x) = φ(x)` and `φ(0) = 0` then `φ ≡ 0` (then to use this for `e^(a+b) = e^a e^b`).
Formalized here: for every differentiable `φ : ℝ → ℝ` with `deriv φ x = φ x` for all `x` and `φ 0 = 0`, `φ x = 0` for all `x`.

Source: https://math.stackexchange.com/questions/659944
-/

namespace OMA.S_mse_659944

theorem main : ∀ φ : ℝ → ℝ, Differentiable ℝ φ → (∀ x, deriv φ x = φ x) → φ 0 = 0 → ∀ x, φ x = 0 := by
  sorry

end OMA.S_mse_659944
