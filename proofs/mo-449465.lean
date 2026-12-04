import OMAStatements.S_mo_449465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  intro d e
  constructor
  · refine ⟨1, (2 : ℚ) • (1 : OMA.S_mo_449465.Mat), isUnit_one, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨(2 : ℚ) • (1 : OMA.S_mo_449465.Mat), (2 : ℚ)⁻¹ • (1 : OMA.S_mo_449465.Mat), ?_, ?_⟩, rfl⟩
      · rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]; norm_num
      · rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]; norm_num
    · rw [one_mul, mul_one]
    · rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · show (2 : ℚ) • (1 : OMA.S_mo_449465.Mat) * OMA.S_mo_449465.mulT
        = (2 : ℚ) • OMA.S_mo_449465.mulT * 1
      rw [smul_mul_assoc, one_mul, mul_one]
  · rintro ⟨a, b, h⟩
    have h2 : OMA.S_mo_449465.gauge b * OMA.S_mo_449465.mulT
        = (2 : ℚ) • OMA.S_mo_449465.mulT * OMA.S_mo_449465.gauge a := h
    have h3 := congrFun (congrFun h2 1) 0
    simp [OMA.S_mo_449465.gauge, OMA.S_mo_449465.mulT, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] at h3
