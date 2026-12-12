import Mathlib

/-!
# Similar matrices have the same trace

The question: let `A` and `B` be `n × n` matrices with `A` similar to `B`. Prove `trace(A) = trace(B)`. Formalized for real matrices, with similarity as `A = P⁻¹ B P` for some `P` with invertible determinant. By `trace(XY) = trace(YX)`, `trace(P⁻¹ B P) = trace(P P⁻¹ B) = trace(B)`.

Source: https://math.stackexchange.com/questions/413414
-/

namespace OMA.S_mse_413414

theorem main : ∀ (n : ℕ) (A B P : Matrix (Fin n) (Fin n) ℝ), IsUnit P.det → A = P⁻¹ * B * P → A.trace = B.trace := by
  sorry

end OMA.S_mse_413414
