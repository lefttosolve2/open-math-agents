import OMAStatements.S_mo_238554

open OMA.S_mo_238554 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hGamma : (∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-t)) = (n.factorial : ℝ) := by
    have h1 := Real.Gamma_nat_eq_factorial n
    have h2 := Real.Gamma_eq_integral (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    rw [← h1, h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ => t ^ n * Real.exp (-t)) (0 : ℝ) hm_pos
  simp only [mul_zero, smul_eq_mul] at hsub
  have hlhs :
      (∫ x : ℝ in Ioi 0, ((m : ℝ) * x) ^ n * Real.exp (-((m : ℝ) * x))) =
      (m : ℝ) ^ n * (∫ x : ℝ in Ioi 0, x ^ n * (Real.exp (-x)) ^ m) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hlhs, hGamma] at hsub
  have hm_pow_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hm_pos.ne'
  calc
    (∫ x : ℝ in Ioi 0, x ^ n * (Real.exp (-x)) ^ m)
        = ((m : ℝ) ^ n)⁻¹ * ((m : ℝ)⁻¹ * (n.factorial : ℝ)) := by
            rw [← hsub, inv_mul_cancel_left₀ hm_pow_ne]
    _ = (n.factorial : ℝ) / (m : ℝ) ^ (n + 1) := by
            rw [pow_succ]
            field_simp [hm_pos.ne', hm_pow_ne]
