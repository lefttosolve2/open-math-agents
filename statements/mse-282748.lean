import Mathlib

/-!
# If a conjugate of X^n is diagonal with distinct entries, so is the conjugate of X

The question asks: if `P⁻¹ Xⁿ P` is a diagonal matrix with distinct eigenvalues for an invertible `P`, is `P⁻¹ X P` also diagonal with distinct eigenvalues? The answer is yes.
Formalized here over `ℂ` for `n > 0`: if `P⁻¹ Xᵏ P = diagonal d` with `d` injective, then `P⁻¹ X P = diagonal e` for some injective `e`.

Source: https://math.stackexchange.com/questions/282748
-/

namespace OMA.S_mse_282748

theorem main : ∀ (m k : ℕ) (X : Matrix (Fin m) (Fin m) ℂ) (P : (Matrix (Fin m) (Fin m) ℂ)ˣ) (d : Fin m → ℂ), 0 < k → Function.Injective d → ((↑(P⁻¹) : Matrix (Fin m) (Fin m) ℂ) * X ^ k * (↑P : Matrix (Fin m) (Fin m) ℂ) = Matrix.diagonal d) → ∃ e : Fin m → ℂ, (↑(P⁻¹) : Matrix (Fin m) (Fin m) ℂ) * X * (↑P : Matrix (Fin m) (Fin m) ℂ) = Matrix.diagonal e ∧ Function.Injective e := by
  sorry

end OMA.S_mse_282748
