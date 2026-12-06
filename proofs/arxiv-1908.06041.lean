import OMAStatements.S_arxiv_1908_06041

open OMA.S_arxiv_1908_06041

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ k _ α
  set z : ℂ := 2 * (a : ℂ) * k
  set d : ℂ := k * (-Complex.cot z)
  set c : ℂ := k * (Complex.sin z)⁻¹
  have hM : intervalDtN a k = !![d, c; c, d] := rfl
  rw [spectrum.mem_iff, hM, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - !![d, c; c, d]).det =
      (α - (d + c)) * (α - (d - c)) := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (rfl | rfl)
    · left; dsimp [d, c, z]; ring
    · right; dsimp [d, c, z]; ring
  · rintro (rfl | rfl)
    · left; dsimp [d, c, z]; ring
    · right; dsimp [d, c, z]; ring
