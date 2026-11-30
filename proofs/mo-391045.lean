import OMAStatements.S_mo_391045

open Real

private theorem integral_cos_phase (m : ℤ) (b : ℝ) :
    (∫ t in (0 : ℝ)..(2 * π), cos ((m : ℝ) * t + b)) =
      if m = 0 then 2 * π * cos b else 0 := by
  split_ifs with hm
  · subst m
    simp [intervalIntegral.integral_const]
  · have hmr : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hd (t : ℝ) :
        HasDerivAt (fun t : ℝ => sin ((m : ℝ) * t + b) / m)
          (cos ((m : ℝ) * t + b)) t := by
      have h₁ : HasDerivAt (fun t : ℝ => (m : ℝ) * t + b) (m : ℝ) t := by
        simpa using (((hasDerivAt_id t).const_mul (m : ℝ)).add_const b)
      simpa [Function.comp_def, hmr] using ((hasDerivAt_sin _).comp t h₁).div_const (m : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
    · rw [add_comm (_ * _) b, sin_add_int_mul_two_pi]
      simp
    · apply Continuous.intervalIntegrable
      fun_prop

private theorem integral_cos_pair (m n : ℤ) (b : ℝ) :
    (∫ t in (0 : ℝ)..(2 * π), cos ((m : ℝ) * t) * cos ((n : ℝ) * t - b)) =
      ((if m - n = 0 then 2 * π * cos b else 0) +
        (if m + n = 0 then 2 * π * cos (-b) else 0)) / 2 := by
  have h (t : ℝ) : cos ((m : ℝ) * t) * cos ((n : ℝ) * t - b) =
      (cos (((m - n : ℤ) : ℝ) * t + b) +
        cos (((m + n : ℤ) : ℝ) * t + -b)) / 2 := by
    have hd : ((m : ℝ) * t) - ((n : ℝ) * t - b) = ((m : ℝ) - n) * t + b := by ring
    have hs : ((m : ℝ) * t) + ((n : ℝ) * t - b) = ((m : ℝ) + n) * t + -b := by ring
    have h := two_mul_cos_mul_cos ((m : ℝ) * t) ((n : ℝ) * t - b)
    rw [hd, hs] at h
    push_cast
    linarith
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    integral_cos_phase, integral_cos_phase] <;>
    (apply Continuous.intervalIntegrable; fun_prop)

theorem OMA.solution : type_of% @OMA.S_mo_391045.main := by
  intro u h₁ h₂
  let a := arccos u
  change (∫ t in (0 : ℝ)..(2 * π), cos t ^ 3 * cos (t - a) ^ 3) = _
  have hexpand (t : ℝ) :
      cos t ^ 3 * cos (t - a) ^ 3 =
        (9 * (cos t * cos (t - a)) + 3 * (cos t * cos (3 * t - 3 * a)) +
         3 * (cos (3 * t) * cos (t - a)) +
         cos (3 * t) * cos (3 * t - 3 * a)) / 16 := by
    rw [show 3 * t - 3 * a = 3 * (t - a) by ring]
    simp only [cos_three_mul]
    ring
  simp_rw [hexpand]
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_div, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul]
  have h₁₁ := integral_cos_pair 1 1 a
  have h₁₃ := integral_cos_pair 1 3 (3 * a)
  have h₃₁ := integral_cos_pair 3 1 a
  have h₃₃ := integral_cos_pair 3 3 (3 * a)
  norm_num at h₁₁ h₁₃ h₃₁ h₃₃
  rw [h₁₁, h₁₃, h₃₁, h₃₃, cos_three_mul, show cos a = u from cos_arccos h₁ h₂]
  ring
