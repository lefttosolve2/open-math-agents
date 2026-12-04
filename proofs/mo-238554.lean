import OMAStatements.S_mo_238554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hn hm'
  have hcongr : (∫ x : ℝ in Set.Ioi 0, x ^ n * (Real.exp (-x)) ^ m) =
      ∫ t : ℝ in Set.Ioi 0, t ^ ((n : ℝ) + 1 - 1) * Real.exp (-((m : ℝ) * t)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    show x ^ n * (Real.exp (-x)) ^ m = x ^ ((n : ℝ) + 1 - 1) * Real.exp (-((m : ℝ) * x))
    rw [add_sub_cancel_right, Real.rpow_natCast, ← Real.exp_nat_mul, mul_neg]
  rw [hcongr, key, Real.Gamma_nat_eq_factorial]
  have h2 : ((1 : ℝ) / (m : ℝ)) ^ ((n : ℝ) + 1) = 1 / (m : ℝ) ^ (n + 1) := by
    have h3 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h3, Real.rpow_natCast, one_div_pow]
  rw [h2]
  field_simp
