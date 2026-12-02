import OMAStatements.S_mo_337425

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  constructor
  · have hinner : ∀ x : ℝ, (∫ _y in -Real.pi..Real.pi, Real.sin x ^ 2) = (2 * Real.pi) * Real.sin x ^ 2 := by
      intro x
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul]
    have hsin2 : (∫ x in -Real.pi..Real.pi, Real.sin x ^ 2) = Real.pi := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t => t / 2 - Real.sin (2 * t) / 4) (Real.sin x ^ 2) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
        have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x := by
          have hmul : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
            simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
          exact (hmul.sin.div_const 4)
        have hsub := h1.sub h2
        have heq : (1 : ℝ) / 2 - Real.cos (2 * x) * 2 / 4 = Real.sin x ^ 2 := by
          rw [Real.cos_two_mul']
          have := Real.sin_sq_add_cos_sq x
          linarith
        rwa [heq] at hsub
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
      have hs1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
      have hs2 : Real.sin (2 * -Real.pi) = 0 := by
        rw [show 2 * -Real.pi = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
      rw [hs1, hs2]
      ring
    rw [hsin2]
    ring
  · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
