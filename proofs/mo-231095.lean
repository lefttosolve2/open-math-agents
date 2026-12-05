import OMAStatements.S_mo_231095
open OMA.S_mo_231095
namespace OMAAux_S_mo_231095

theorem main_aux : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
    Matrix.det A ≠ 0 → Matrix.det B ≠ 0 →
    |Matrix.det (A*B)| ^ c • (A*B) = (|Matrix.det A| ^ c • A) * (|Matrix.det B| ^ c • B) ∧
    Matrix.det (|Matrix.det A| ^ c • A) ≠ 0  := by
  intro n A B c hA hB
  constructor
  · rw [Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), smul_mul_smul_comm]
  · rw [Matrix.det_smul]
    have : 0 < |Matrix.det A| ^ c := Real.rpow_pos_of_pos (abs_pos.mpr hA) c
    exact mul_ne_zero (pow_ne_zero _ this.ne') hA
end OMAAux_S_mo_231095

theorem OMA.solution : type_of% @OMA.S_mo_231095.main := by exact @OMAAux_S_mo_231095.main_aux
