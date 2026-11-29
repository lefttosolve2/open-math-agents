import OMAStatements.S_mo_338869
import Mathlib

open OMA.S_mo_338869

theorem OMA.solution : type_of% @OMA.S_mo_338869.main := by
  have root : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.trace = 0 → M.det = 1 / 2 →
      ∀ z : ℂ, Polynomial.eval z ((M.map (algebraMap ℝ ℂ)).charpoly) = 0 → z.im ≠ 0 ∧ ‖z‖ < 1 := by
    intro M ht hd z hz
    rw [Matrix.charpoly_fin_two] at hz
    have ht' : (M.map (algebraMap ℝ ℂ)).trace = 0 := by
      rw [Matrix.trace_fin_two] at ht ⊢
      simp only [Matrix.map_apply]
      rw [← map_add, ht, map_zero]
    have hd' : (M.map (algebraMap ℝ ℂ)).det = 1 / 2 := by
      rw [Matrix.det_fin_two] at hd ⊢
      simp only [Matrix.map_apply]
      rw [← map_mul, ← map_mul, ← map_sub, hd]
      simp
    rw [ht', hd'] at hz
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, zero_mul, sub_zero] at hz
    have hz2 : z ^ 2 = -(1 / 2) := by linear_combination hz
    have hre := congrArg Complex.re hz2
    have him := congrArg Complex.im hz2
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im] at hre him
    norm_num at hre him
    constructor
    · intro h0
      rw [h0] at hre
      nlinarith [sq_nonneg z.re]
    · have hn : ‖z‖ ^ 2 = 1 / 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have him2 : z.re * z.im = 0 := by linarith
        rcases mul_eq_zero.mp him2 with h | h
        · rw [h] at hre ⊢; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
        · rw [h] at hre ⊢; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      nlinarith [norm_nonneg z]
  refine ⟨!![0, 2; -1/4, 0], !![0, -1/4; 2, 0], root _ ?_ ?_, root _ ?_ ?_, ?_⟩
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.det_fin_two]; norm_num
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.det_fin_two]; norm_num
  · intro x hx
    have hAB : (!![0, 2; -1/4, 0] * !![0, -1/4; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![4, 1/16] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hAB]
    have hpow : ∀ n : ℕ, |Matrix.mulVec ((Matrix.diagonal ![(4 : ℝ), 1/16]) ^ n) x 0| = 4 ^ n * |x 0| := by
      intro n
      rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal]
      simp [abs_mul]
    simp only [hpow]
    apply Filter.Tendsto.atTop_mul_const (abs_pos.mpr hx)
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
