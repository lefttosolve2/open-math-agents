import OMAStatements.S_mo_288295
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288295.main := by
  intro d x hx
  have ha : 0 < ‖x 0 - x 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
  have hΔ : (fun l : ℝ => (OMA.S_mo_288295.gaussKernel x l).det) =
      fun l : ℝ => 1 - Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) *
        Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) := by
    funext l
    rw [Matrix.det_fin_two]
    simp only [OMA.S_mo_288295.gaussKernel, Matrix.of_apply, sub_self, norm_zero]
    rw [norm_sub_rev (x 1) (x 0)]
    simp
  have h1 : HasDerivAt (fun l : ℝ => -(l * ‖x 0 - x 1‖ ^ 2)) (-(1 * ‖x 0 - x 1‖ ^ 2)) 0 :=
    ((hasDerivAt_id' (0:ℝ)).mul_const (‖x 0 - x 1‖ ^ 2)).neg
  have h2 := h1.exp
  have h3 := (h2.mul h2).const_sub 1
  have h4 : HasDerivAt (fun l : ℝ => 1 - Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) *
      Real.exp (-(l * ‖x 0 - x 1‖ ^ 2))) (2 * ‖x 0 - x 1‖ ^ 2) 0 := by
    refine h3.congr_deriv ?_
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, mul_one]
    ring
  refine ⟨?_, fun k hk => ?_⟩
  · show iteratedDeriv 1 _ 0 ≠ 0
    rw [iteratedDeriv_one, hΔ, h4.deriv]
    exact (mul_pos two_pos ha).ne'
  · by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    apply hk
    rw [iteratedDeriv_zero]
    simp [OMA.S_mo_288295.gaussKernel, Matrix.det_fin_two]
