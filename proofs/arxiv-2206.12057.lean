import OMAStatements.S_arxiv_2206_12057

open Matrix OMA.S_arxiv_2206_12057 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht
  dsimp only
  have hS : radical ^ 2 = (-3 : ℂ) := by
    unfold radical
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hroot : root = (1 + radical) / 2 := by
    unfold root
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    unfold radical
    ring
  have hroot₂ : root ^ 2 = (-1 + radical) / 2 := by
    rw [hroot]
    linear_combination (1 / 4 : ℂ) * hS
  have hS3 : radical ^ 3 = (-3 : ℂ) * radical := by
    rw [pow_succ, hS]
  rw [hroot₂]
  apply Matrix.ext
  intro i j
  simp only [pow_succ, pow_zero, one_mul, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [adoMatrix, Matrix.of_apply, Matrix.cons_val, Fin.sum_univ_succ, Matrix.one_apply]
  all_goals
    field_simp [ht]
    ring_nf
  all_goals simp only [hS3, hS] <;> ring
