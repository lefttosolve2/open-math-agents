import OMAStatements.S_mo_41739
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41739.main := by
  intro v w hv hw
  unfold OMA.S_mo_41739.roundDist OMA.S_mo_41739.dFS
  have hc0 : 0 ≤ ‖OMA.S_mo_41739.inner2 v w‖ := norm_nonneg _
  have key : ∑ i, OMA.S_mo_41739.toSphere v i * OMA.S_mo_41739.toSphere w i
      = 2 * ‖OMA.S_mo_41739.inner2 v w‖ ^ 2 - 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_apply] at hv hw
    rw [Complex.normSq_apply] at hv hw
    simp only [Fin.sum_univ_three, OMA.S_mo_41739.toSphere, OMA.S_mo_41739.inner2,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val]
    linear_combination (-((w 0).re * (w 0).re + (w 0).im * (w 0).im + ((w 1).re * (w 1).re + (w 1).im * (w 1).im))) * hv - hw
  rw [key]
  generalize ‖OMA.S_mo_41739.inner2 v w‖ = c at hc0
  rcases le_or_gt c 1 with h1 | h1
  · have h2 : 2 * c ^ 2 - 1 = Real.cos (2 * Real.arccos c) := by
      rw [Real.cos_two_mul, Real.cos_arccos (by linarith) h1]
    rw [h2, Real.arccos_cos]
    · have := Real.arccos_nonneg c
      linarith
    · have := Real.arccos_le_pi_div_two.mpr hc0
      linarith
  · rw [Real.arccos_eq_zero.mpr h1.le, Real.arccos_eq_zero.mpr (by nlinarith)]
    simp
