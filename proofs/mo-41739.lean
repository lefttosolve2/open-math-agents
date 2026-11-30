import OMAStatements.S_mo_41739
import Mathlib

open OMA.S_mo_41739

theorem OMA.solution : type_of% @OMA.S_mo_41739.main := by
  intro v w hv hw
  have hc2 : ‖inner2 v w‖ ^ 2 = Complex.normSq (inner2 v w) := Complex.sq_norm _
  have hdot : ∑ i, toSphere v i * toSphere w i = 2 * ‖inner2 v w‖ ^ 2 - 1 := by
    rw [hc2]
    simp only [toSphere, inner2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at hv hw ⊢
    linear_combination
      (-((w 0).re * (w 0).re + (w 0).im * (w 0).im + ((w 1).re * (w 1).re + (w 1).im * (w 1).im))) * hv
        - hw
  have hle : Complex.normSq (inner2 v w) ≤ 1 := by
    have key : (Complex.normSq (v 0) + Complex.normSq (v 1)) * (Complex.normSq (w 0) + Complex.normSq (w 1))
        - Complex.normSq (inner2 v w) = Complex.normSq (v 0 * w 1 - v 1 * w 0) := by
      simp only [inner2, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [hv, hw] at key
    have := Complex.normSq_nonneg (v 0 * w 1 - v 1 * w 0)
    linarith
  have hc0 : 0 ≤ ‖inner2 v w‖ := norm_nonneg _
  have hc1 : ‖inner2 v w‖ ≤ 1 := by nlinarith
  unfold roundDist dFS
  rw [hdot]
  have hθ := Real.cos_arccos (by linarith : (-1 : ℝ) ≤ ‖inner2 v w‖) hc1
  have hcos : 2 * ‖inner2 v w‖ ^ 2 - 1 = Real.cos (2 * Real.arccos ‖inner2 v w‖) := by
    rw [Real.cos_two_mul, hθ]
  have h2 : Real.arccos ‖inner2 v w‖ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 hc0
  rw [hcos, Real.arccos_cos (by linarith [Real.arccos_nonneg ‖inner2 v w‖]) (by linarith)]
