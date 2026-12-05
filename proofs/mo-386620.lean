import OMAStatements.S_mo_386620
import Mathlib

/-!
# Proof for MathOverflow 386620: Explicit trilinear form on M₃(ℚ)

Proves `OMA.S_mo_386620.main`:
1. The trilinear form `omega A B C = ((A * B - B * A) * C).trace` on `3 × 3` rational matrices
   is cyclically symmetric (`omega A B C = omega B C A`) and alternating (`omega A A C = 0`
   and `omega A B A = 0`).
2. The traceless matrix units `E₀₁`, `E₁₂`, `E₂₀` satisfy `omega E₀₁ E₁₂ E₂₀ = 1`.
-/

open OMA.S_mo_386620

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  constructor
  · intro A B C
    refine ⟨?_, ?_, ?_⟩
    · simp only [omega, sub_mul, Matrix.trace_sub]
      rw [mul_assoc A B C, Matrix.trace_mul_comm A (B * C)]
      rw [Matrix.trace_mul_comm (B * A) C, mul_assoc C B A]
    · simp [omega]
    · simp only [omega, sub_mul, Matrix.trace_sub]
      rw [mul_assoc A B A, Matrix.trace_mul_comm A (B * A), sub_self]
  · refine ⟨Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]],
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]],
      Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ?_, ?_, ?_, ?_⟩
    all_goals
      simp [omega, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
