import OMAStatements.S_mo_288295
import Mathlib

/-! For two points at squared distance r > 0 the determinant is Δ(λ) = 1 - exp(-λr)², so Δ(0) = 0 and
Δ'(0) = 2r ≠ 0. -/

theorem OMA.solution : type_of% @OMA.S_mo_288295.main := by
  intro d x hx
  have hr0 : 0 < ‖x 0 - x 1‖ ^ 2 := by
    have : 0 < ‖x 0 - x 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    positivity
  have hdet : (fun l : ℝ => (OMA.S_mo_288295.gaussKernel x l).det) =
      fun l => 1 - Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) * Real.exp (-(l * ‖x 0 - x 1‖ ^ 2)) := by
    funext l
    rw [Matrix.det_fin_two]
    simp only [OMA.S_mo_288295.gaussKernel, Matrix.of_apply, sub_self, norm_zero,
      norm_sub_rev (x 1) (x 0)]
    simp
  generalize ‖x 0 - x 1‖ ^ 2 = r at hr0 hdet
  have h1 : HasDerivAt (fun l : ℝ => Real.exp (-(l * r))) (Real.exp (-(0 * r)) * -(1 * r)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const r).neg.exp
  have hderiv : HasDerivAt (fun l : ℝ => 1 - Real.exp (-(l * r)) * Real.exp (-(l * r))) (2 * r) 0 := by
    refine ((h1.mul h1).const_sub 1).congr_deriv ?_
    simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, mul_one, mul_neg, neg_mul, neg_neg, neg_add_rev]
    ring
  rw [hdet]
  constructor
  · show iteratedDeriv 1 _ 0 ≠ 0
    rw [iteratedDeriv_one, hderiv.deriv]
    exact mul_ne_zero two_ne_zero hr0.ne'
  · intro k hk
    by_contra hlt
    push_neg at hlt
    interval_cases k
    simp at hk
