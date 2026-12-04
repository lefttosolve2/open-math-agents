import OMAStatements.S_mo_238554

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ) + 1) (r := m) (by positivity) hm'
  have hcongr : ∫ x : ℝ in Set.Ioi 0, x ^ n * (Real.exp (-x)) ^ m =
      ∫ t : ℝ in Set.Ioi 0, t ^ ((n:ℝ) + 1 - 1) * Real.exp (-((m:ℝ) * t)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [add_sub_cancel_right, Real.rpow_natCast, ← Real.exp_nat_mul]
    ring_nf
  rw [hcongr, h, Real.Gamma_nat_eq_factorial,
    show (n:ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [one_div, inv_pow, inv_mul_eq_div]
