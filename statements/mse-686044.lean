import Mathlib

/-!
# f(P⁻¹AP) = P⁻¹ f(A) P for a polynomial f

The question: let `f` be a polynomial and `A` an `n × n` matrix; show that `f(P⁻¹AP) = P⁻¹ f(A) P` for every invertible `P` (the question also asks for a simultaneous unitary triangularization, which is not formalized here). Stated for real matrices and real polynomials. `(P⁻¹AP)ᵏ = P⁻¹AᵏP` by induction, and both sides are linear in `f`.

Source: https://math.stackexchange.com/questions/686044
-/

namespace OMA.S_mse_686044

theorem main : ∀ (n : ℕ) (f : Polynomial ℝ) (A P : Matrix (Fin n) (Fin n) ℝ), IsUnit P.det → Polynomial.aeval (P⁻¹ * A * P) f = P⁻¹ * Polynomial.aeval A f * P := by
  sorry

end OMA.S_mse_686044
