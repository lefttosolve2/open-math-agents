import OMAStatements.S_mse_2264329
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2264329.main := by
  intro f l hf hd x
  have hg : ∀ y, HasDerivAt (fun y => f y * Real.exp (-(l * y))) 0 y := by
    intro y
    have h1 : HasDerivAt (fun y => Real.exp (-(l * y))) (Real.exp (-(l * y)) * -(l * 1)) y :=
      ((hasDerivAt_id y).const_mul l).neg.exp
    have h2 := (hf y).hasDerivAt.mul h1
    rw [hd y] at h2
    refine h2.congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
