import OMAStatements.S_arxiv_1908_06041

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ k _ α
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  simp only [OMA.S_arxiv_1908_06041.intervalDtN, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    if_true]
  rw [if_neg (by decide : (0 : Fin 2) ≠ 1), if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have hfactor :
      (α * 1 - k * -Complex.cot (2 * (a : ℂ) * k)) *
          (α * 1 - k * -Complex.cot (2 * (a : ℂ) * k)) -
        (α * 0 - k * (Complex.sin (2 * (a : ℂ) * k))⁻¹) *
          (α * 0 - k * (Complex.sin (2 * (a : ℂ) * k))⁻¹) =
      (α - k * ((Complex.sin (2 * (a : ℂ) * k))⁻¹ - Complex.cot (2 * (a : ℂ) * k))) *
        (α - k * (-(Complex.sin (2 * (a : ℂ) * k))⁻¹ - Complex.cot (2 * (a : ℂ) * k))) := by
    ring
  rw [hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]
