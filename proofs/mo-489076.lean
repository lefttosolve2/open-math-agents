import OMAStatements.S_mo_489076

open OMA.S_mo_489076

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_489076.main := by
  intro A _ _ _ sep I _
  let B := A ⧸ I
  constructor
  · rintro ⟨S, e, he⟩
    let f : B →L[ℂ] ℂ :=
      (ContinuousLinearMap.apply ℂ ℂ (1 : A)).comp (S.subtypeL.comp e.toContinuousLinearMap)
    have hc : ContinuousAt (fun w : S => ‖e.symm w‖) (0 : S) :=
      (continuous_norm.comp e.symm.continuous).continuousAt
    obtain ⟨δ, hδ, hInv⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
    let u : ℝ := δ / 2
    have hu : 0 < u := half_pos hδ
    refine ⟨{z : B | u ≤ (f z).re}, isClosed_le continuous_const
      (Complex.continuous_re.comp f.continuous), ?_, ?_, ?_⟩
    · exact (convex_halfSpace_re_ge u).linear_preimage (f.restrictScalars ℝ).toLinearMap
    · change ¬ u ≤ (f 0).re
      simpa only [map_zero, Complex.zero_re] using hu.not_ge
    · intro x hx
      let z : B := Ideal.Quotient.mk I x
      let g : A →L[ℂ] ℂ := (e z).val
      have hbig : u < ‖g‖ := by
        apply (half_lt_self hδ).trans_le
        by_contra! h
        have hdist : dist (e z) 0 < δ := by
          change dist g (0 : A →L[ℂ] ℂ) < δ
          rwa [dist_zero_right]
        have hsmall := hInv hdist
        rw [e.symm_apply_apply, map_zero, norm_zero, dist_zero_right,
          Real.norm_of_nonneg (norm_nonneg _)] at hsmall
        exact (not_lt_of_ge hx.ge) hsmall
      have hex : ∃ b : A, ‖b‖ = 1 ∧ u < ‖g b‖ := by
        by_contra! h
        exact hbig.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm hu.le h)
      obtain ⟨b, hb, hgb⟩ := hex
      have hn : g b ≠ 0 := norm_pos_iff.mp (hu.trans hgb)
      let c : ℂ := (‖g b‖ : ℂ) / g b
      have hc : ‖c‖ = 1 := by
        simp [c, norm_div, abs_of_nonneg (norm_nonneg _), norm_ne_zero_iff.mpr hn]
      let d : A := c • b
      have hd : ‖d‖ ≤ 1 := by simp [d, norm_smul, hc, hb]
      refine ⟨d, x * d, hd, fun χ => map_mul χ x d, ?_⟩
      have hval : f (Ideal.Quotient.mk I (x * d)) = g d := by
        change (e (Ideal.Quotient.mk I (x * d))).val 1 = _
        rw [mul_comm x d, map_mul, he d z 1, mul_one]
      change u ≤ (f (Ideal.Quotient.mk I (x * d))).re
      rw [hval, show g d = (‖g b‖ : ℂ) by
        change g (c • b) = _
        rw [map_smul, smul_eq_mul]
        exact div_mul_cancel₀ _ hn]
      simpa using hgb.le
  · rintro ⟨C, hClosed, hConvex, hZero, hMeet⟩
    obtain ⟨f, u, hu, hf⟩ :=
      RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hConvex hClosed hZero
    have hu' : 0 < u := by simpa using hu
    let q : A →L[ℂ] B :=
      (Ideal.Quotient.mkₐ ℂ I).toLinearMap.mkContinuous 1 fun b => by
        rw [one_mul]
        exact Ideal.Quotient.norm_mk_le I b
    let F : B →L[ℂ] A →L[ℂ] ℂ := ContinuousLinearMap.precompL A
      ((ContinuousLinearMap.compL ℂ B B ℂ f).comp (ContinuousLinearMap.mul ℂ B)) q
    have hF (z : B) (b : A) : F z b = f (Ideal.Quotient.mk I b * z) := rfl
    have hLower (z : B) (hz : ‖z‖ = 1) : u ≤ ‖F z‖ := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨b, y, hb, hy, hyC⟩ := hMeet x hz
      have hy' : y = b * x :=
        sep _ _ fun χ => by rw [hy χ, map_mul, mul_comm]
      have hu'' : u < (f (Ideal.Quotient.mk I y)).re := hf _ hyC
      rw [hy', map_mul, ← hF] at hu''
      exact hu''.le.trans ((Complex.re_le_norm _).trans
        (((F _).le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)))
    let K : NNReal := ⟨u⁻¹, inv_nonneg.mpr hu'.le⟩
    have ha : AntilipschitzWith K F := by
      apply antilipschitz_of_bound_of_norm_one F
      intro z hz
      change 1 ≤ u⁻¹ * ‖F z‖
      exact (inv_mul_cancel₀ hu'.ne').ge.trans
        (mul_le_mul_of_nonneg_left (hLower z hz) (inv_nonneg.mpr hu'.le))
    let e : B ≃ₗ[ℂ] F.toLinearMap.range := LinearEquiv.ofInjective F.toLinearMap ha.injective
    have ha' : AntilipschitzWith K e := fun x y => ha x y
    let E : B ≃L[ℂ] F.toLinearMap.range :=
      { toLinearEquiv := e
        continuous_toFun := F.continuous.codRestrict (fun x => LinearMap.mem_range_self F.toLinearMap x)
        continuous_invFun := (ha'.to_rightInverse e.apply_symm_apply).continuous }
    refine ⟨F.toLinearMap.range, E, ?_⟩
    intro a z b
    change F (Ideal.Quotient.mk I a * z) b = F z (a * b)
    simp only [hF, map_mul]
    congr 1
    ac_rfl
