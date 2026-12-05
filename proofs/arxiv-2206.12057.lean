import OMAStatements.S_arxiv_2206_12057

namespace OMA.S_arxiv_2206_12057

theorem radical_sq : radical ^ 2 = -3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [radical, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs]
  norm_num

theorem root_sq : root ^ 2 = (radical - 1) / 2 := by
  have hroot : root = (1 + radical) / 2 := by
    rw [root, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three, Complex.ofReal_div, Complex.ofReal_div]
    push_cast
    unfold radical
    ring
  rw [hroot]
  linear_combination radical_sq / 4

set_option maxHeartbeats 4000000 in
theorem ado_cubic (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) :
    let R := adoMatrix t s
    R ^ 3 = -((s - 1) / 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      ((s - 1) / 2 / t ^ 2 - 1 + t ^ 2) • R ^ 2 +
      ((s - 1) / 2 / t ^ 2 - (s - 1) / 2 + t ^ 2) • R := by
  have hs3 : s ^ 3 = -3 * s := by rw [pow_succ, hs]
  dsimp only
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> fin_cases j <;> simp [adoMatrix]
  all_goals
    field_simp [ht]
    ring_nf <;> simp only [hs, hs3] <;> ring

end OMA.S_arxiv_2206_12057

open OMA.S_arxiv_2206_12057

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht
  rw [root_sq]
  exact ado_cubic t radical ht radical_sq
