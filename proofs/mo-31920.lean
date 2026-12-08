import OMAStatements.S_mo_31920

open OMA.S_mo_31920

theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have hd0 (u : ℝ) :
      deriv (fun s => latitude r h s 0) u = -r * Real.sin u := by
    simpa [latitude, mul_neg, neg_mul] using
      ((Real.hasDerivAt_cos u).const_mul r).deriv
  have hd1 (u : ℝ) :
      deriv (fun s => latitude r h s 1) u = r * Real.cos u := by
    simpa [latitude] using ((Real.hasDerivAt_sin u).const_mul r).deriv
  have hd2 (u : ℝ) :
      deriv (fun s => latitude r h s 2) u = 0 := by
    simp [latitude]
  have hdd0 :
      deriv (fun s => deriv (fun u => latitude r h u 0) s) t =
        -r * Real.cos t := by
    have hfun : (fun s => deriv (fun u => latitude r h u 0) s) =
        (fun s => -r * Real.sin s) := by
      funext s
      exact hd0 s
    rw [hfun]
    exact ((Real.hasDerivAt_sin t).const_mul (-r)).deriv
  have hdd1 :
      deriv (fun s => deriv (fun u => latitude r h u 1) s) t =
        -r * Real.sin t := by
    have hfun : (fun s => deriv (fun u => latitude r h u 1) s) =
        (fun s => r * Real.cos s) := by
      funext s
      exact hd1 s
    rw [hfun]
    simpa [mul_neg, neg_mul] using
      ((Real.hasDerivAt_cos t).const_mul r).deriv
  have hdd2 :
      deriv (fun s => deriv (fun u => latitude r h u 2) s) t = 0 := by
    have hfun : (fun s => deriv (fun u => latitude r h u 2) s) =
        (fun _ => 0) := by
      funext s
      exact hd2 s
    rw [hfun]
    simp
  have hsphere : sqNorm (latitude r h t) = 1 := by
    simp [sqNorm, latitude]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t + hh
  have hperiod : latitude r h (t + 2 * Real.pi) = latitude r h t := by
    funext i
    fin_cases i <;>
      simp [latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hspeed :
      sqNorm (fun i => deriv (fun s => latitude r h s i) t) = r ^ 2 := by
    simp [sqNorm, hd0, hd1, hd2]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  have hacc : tangentAcceleration r h t =
      ![-r * h ^ 2 * Real.cos t, -r * h ^ 2 * Real.sin t, r ^ 2 * h] := by
    funext i
    fin_cases i
    · simp [tangentAcceleration, hdd0, latitude]
      linear_combination (r * Real.cos t) * hh
    · simp [tangentAcceleration, hdd1, latitude]
      linear_combination (r * Real.sin t) * hh
    · simp [tangentAcceleration, hdd2, latitude]
  have haccNorm : sqNorm (tangentAcceleration r h t) = r ^ 2 * h ^ 2 := by
    rw [hacc]
    simp [sqNorm]
    linear_combination
      (r ^ 2 * h ^ 4) * Real.sin_sq_add_cos_sq t + (r ^ 2 * h ^ 2) * hh
  have hcurvature :
      sqNorm (tangentAcceleration r h t) / r ^ 4 = h ^ 2 / r ^ 2 := by
    rw [haccNorm]
    field_simp [ne_of_gt hr] <;> ring
  exact ⟨hsphere, hperiod, hspeed, hcurvature⟩
