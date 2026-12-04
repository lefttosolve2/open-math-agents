import OMAStatements.S_mo_449465

open Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  open OMA.S_mo_449465 in
  change (∃ u v : Mat, IsUnit u ∧ IsUnit v ∧
      u * mulT = mulT * u ∧ v * mulT = mulT * v ∧ v * mulT = (2 : ℚ) • mulT * u) ∧
    ¬ ∃ a b : ℚ, gauge b * mulT = ((2 : ℚ) • mulT) * gauge a
  open OMA.S_mo_449465 in
  constructor
  · refine ⟨1, (2 : ℚ) • 1, isUnit_one, ?_, by simp, ?_, ?_⟩
    · refine isUnit_iff_exists_inv.mpr ⟨(1 / 2 : ℚ) • 1, ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
      norm_num
    · simp [Matrix.smul_mul, Matrix.mul_smul]
    · simp [Matrix.smul_mul]
  · rintro ⟨a, b, hab⟩
    have h := congrArg (fun M : Mat => M 1 0) hab
    norm_num [OMA.S_mo_449465.gauge, mulT, Matrix.mul_apply, Fin.sum_univ_two] at h
