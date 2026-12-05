import OMAStatements.S_mo_238554

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hn1 hmpos
  have hcongr : (∫ x : ℝ in Set.Ioi 0, x ^ n * (Real.exp (-x)) ^ m) =
      ∫ t : ℝ in Set.Ioi 0, t ^ ((n : ℝ) + 1 - 1) * Real.exp (-((m : ℝ) * t)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    have h1 : x ^ ((n : ℝ) + 1 - 1) = x ^ n := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    have h2 : Real.exp (-((m : ℝ) * x)) = (Real.exp (-x)) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    show x ^ n * (Real.exp (-x)) ^ m = x ^ ((n : ℝ) + 1 - 1) * Real.exp (-((m : ℝ) * x))
    rw [h1, h2]
  have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcongr, key, Real.Gamma_nat_eq_factorial, hcast, Real.rpow_natCast, one_div, inv_pow]
  ring
