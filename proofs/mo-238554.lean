import OMAStatements.S_mo_238554
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ) + 1) (r := m) (by positivity) hm'
  have e : Set.EqOn (fun x : ℝ => x ^ n * (Real.exp (-x)) ^ m)
      (fun x : ℝ => x ^ ((n:ℝ) + 1 - 1) * Real.exp (-((m:ℝ) * x))) (Set.Ioi 0) := by
    intro x hx
    simp only
    rw [add_sub_cancel_right, Real.rpow_natCast, ← Real.exp_nat_mul, mul_neg]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e, key, Real.Gamma_nat_eq_factorial]
  have : (1 / (m:ℝ)) ^ ((n:ℝ) + 1) = (1 / (m:ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [this, one_div_pow]
  field_simp
