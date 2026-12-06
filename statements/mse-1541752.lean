import Mathlib

/-!
# If λ is an eigenvalue of an orthogonal C, then 1/λ is an eigenvalue of Cᵀ

The question: `C` is an orthogonal matrix; if `λ` is an eigenvalue of `C`, prove `1/λ` is an eigenvalue of `Cᵀ`. Stated for a real `n × n` matrix with `CᵀC = I` and a real eigenvalue `λ` with eigenvector `v ≠ 0`, showing `Cᵀv = λ⁻¹v`. From `Cv = λv`, `v = CᵀCv = λ Cᵀv`; so `λ ≠ 0` and `Cᵀv = λ⁻¹v`.

Source: https://math.stackexchange.com/questions/1541752
-/

namespace OMA.S_mse_1541752

theorem main : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℝ), C.transpose * C = 1 → v ≠ 0 → Matrix.mulVec C v = c • v → Matrix.mulVec C.transpose v = c⁻¹ • v := by
  sorry

end OMA.S_mse_1541752
