import OMAStatements.S_mo_312885

lemma int_sinh (R a : ℝ) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..a, R * Real.sinh (r / R) = R ^ 2 * (Real.cosh (a / R) - 1) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun r : ℝ => R ^ 2 * Real.cosh (r / R))
      (R * Real.sinh (x / R)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => r / R) (1 / R) x := (hasDerivAt_id x).div_const R
    have h2 := (Real.hasDerivAt_cosh (x / R)).comp x h1
    have h3 := h2.const_mul (R ^ 2)
    refine h3.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_312885.main := by
  refine ⟨?_, ?_⟩
  · intro R a hR ha f area rim
    have hI : area = 2 * Real.pi * (R ^ 2 * (Real.cosh (a / R) - 1)) := by
      simp only [area, f]; rw [int_sinh R a hR]
    have hd : deriv f a = Real.cosh (a / R) := by
      have h1 : HasDerivAt (fun r : ℝ => r / R) (1 / R) a := (hasDerivAt_id a).div_const R
      have h2 := ((Real.hasDerivAt_sinh (a / R)).comp a h1).const_mul R
      have h4 : deriv f a = _ := HasDerivAt.deriv h2
      rw [h4]
      field_simp
    have hs : 0 < Real.sinh (a / R) := Real.sinh_pos_iff.mpr (div_pos ha hR)
    have hfa : f a = R * Real.sinh (a / R) := rfl
    have hfne : f a ≠ 0 := by rw [hfa]; positivity
    have e1 : (-1 / R ^ 2) * area = 2 * Real.pi * (1 - Real.cosh (a / R)) := by
      rw [hI]; field_simp; ring
    have e2 : (deriv f a / f a) * rim = 2 * Real.pi * Real.cosh (a / R) := by
      simp only [rim]; rw [hd]; field_simp
    exact ⟨e1, e2, by rw [e1, e2]; ring⟩
  · intro R hR
    refine ⟨R * Real.log 2, by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity, ?_, ?_⟩
    all_goals
      have hc : Real.cosh (R * Real.log 2 / R) = 5 / 4 := by
        rw [mul_div_cancel_left₀ _ hR.ne', Real.cosh_eq, Real.exp_log (by norm_num),
          Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      rw [hc]
      ring
