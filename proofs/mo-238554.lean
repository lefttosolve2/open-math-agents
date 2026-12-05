import OMAStatements.S_mo_238554
import Mathlib

open MeasureTheory Set
open OMA.S_mo_238554 in
theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have e : ∫ x : ℝ in Ioi 0, x ^ n * (Real.exp (-x)) ^ m =
      ∫ x : ℝ in Ioi 0, x ^ (((n:ℝ) + 1) - 1) * Real.exp (-((m:ℝ) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hm', Real.Gamma_nat_eq_factorial]
  rw [show ((n:ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [div_pow, one_pow]; ring
