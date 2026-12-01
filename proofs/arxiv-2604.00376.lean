import OMAStatements.S_arxiv_2604_00376

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00376.main := by
  intro a ha ha3
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    nlinarith [Real.pi_pos]
  · rintro R hR ⟨profile, flux, _, hfc, h0, _, hd1, hd2, _, hfR⟩
    have hc1 : ContinuousOn (fun r : ℝ => flux r + r ^ 3 / 3) (Set.Icc 0 1) :=
      (hfc.mono (Set.Icc_subset_Icc le_rfl hR.le)).add (by fun_prop)
    obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => flux r + r ^ 3 / 3)
      (fun _ => 0) zero_lt_one hc1 (fun r hr => by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (r ^ 2) r := by
          exact ((hasDerivAt_pow 3 r).div_const 3).congr_deriv (by norm_num)
        exact ((hd1 r hr).add h2).congr_deriv (by ring))
    have e1 : flux 1 = -1 / 3 := by
      simp only [h0] at hcd
      norm_num at hcd
      linarith
    have hc2 : ContinuousOn flux (Set.Icc 1 R) :=
      hfc.mono (Set.Icc_subset_Icc zero_le_one le_rfl)
    obtain ⟨c2, _, hcd2⟩ := exists_hasDerivAt_eq_slope flux (fun _ => 0) hR hc2
      (fun r hr => hd2 r hr)
    have hne : R - 1 ≠ 0 := by linarith
    rw [eq_div_iff hne] at hcd2
    have e2 : flux R = -1 / 3 := by linarith
    have hR2 : 0 < R ^ 2 := by positivity
    have hR10 : 0 < R ^ 10 := by positivity
    have key : |flux R / R ^ 2| = 1 / (3 * R ^ 2) := by
      rw [e2, abs_div, abs_of_pos hR2, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num]
      field_simp
    rw [key, div_eq_div_iff (by positivity) hR10.ne'] at hfR
    have h8 : 1 < R ^ 8 := one_lt_pow₀ hR (by norm_num)
    have h10 : R ^ 10 = R ^ 8 * R ^ 2 := by ring
    nlinarith [mul_lt_mul_of_pos_right h8 hR2, mul_lt_mul_of_pos_right ha3 hR2]
