import OMAStatements.S_mo_449875

open MeasureTheory

private lemma exp_neg_abs_integrable :
    Integrable (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-|x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) volume := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hx
    rw [abs_of_pos hx]
    ring_nf
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iio 0) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0) |>.mpr hpos
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext x; simp] at hcomp
    refine hcomp.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp only [Function.comp_apply, abs_neg]
  have h0 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) ({0} : Set ℝ) volume :=
    (Real.continuous_exp.comp continuous_abs.neg).continuousOn.integrableOn_compact isCompact_singleton
  have hle0 : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) volume := by
    rw [show (Set.Iic (0 : ℝ)) = Set.Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
    exact hneg.union h0
  have hall : Integrable (fun x : ℝ => Real.exp (-|x|)) volume := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by
      ext x; simp]
    exact hle0.union hpos
  exact hall.const_mul (1 / 2)

theorem OMA.solution : type_of% @OMA.S_mo_449875.main := by
  refine ⟨fun x => by dsimp [OMA.S_mo_449875.p]; positivity, ?_, ?_, ?_⟩
  · have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-|x|) = 1 := by
      have hcongr : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-|x|) =
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-1 * x) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [abs_of_pos hx]; ring_nf
      rw [hcongr, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
      norm_num
    have h2 : ∫ x in Set.Iic (0 : ℝ), Real.exp (-|x|) = 1 := by
      rw [integral_Iic_eq_integral_Iio]
      have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0)
      have hpre : Neg.neg ⁻¹' (Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by
        ext x; simp
      rw [hpre] at hneg
      have hsim : ∫ x in Set.Iio (0 : ℝ), Real.exp (-|(-x)|) = ∫ x in Set.Iio (0 : ℝ), Real.exp (-|x|) := by
        refine setIntegral_congr_fun measurableSet_Iio fun x _ => by simp [abs_neg]
      rw [← hsim, hneg, h1]
    have hall : ∫ x : ℝ, OMA.S_mo_449875.p x =
        (∫ x in Set.Iic (0 : ℝ), OMA.S_mo_449875.p x) +
        (∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_449875.p x) := by
      have := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) exp_neg_abs_integrable
      rw [Set.compl_Iic] at this
      exact this.symm
    rw [hall]
    dsimp [OMA.S_mo_449875.p]
    rw [integral_const_mul, integral_const_mul, h1, h2]
    norm_num
  · intro hdiff
    have hd := hdiff.hasDerivAt
    have hdR : HasDerivWithinAt OMA.S_mo_449875.p (-(1 / 2 : ℝ)) (Set.Ici 0) 0 := by
      have hbase : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-x)) (-(1 / 2 : ℝ)) 0 := by
        have := ((hasDerivAt_neg (0 : ℝ)).exp).const_mul (1 / 2 : ℝ)
        simpa using this
      refine hbase.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [OMA.S_mo_449875.p])
      dsimp [OMA.S_mo_449875.p]
      rw [abs_of_nonneg hx]
    have hdL : HasDerivWithinAt OMA.S_mo_449875.p (1 / 2 : ℝ) (Set.Iic 0) 0 := by
      have hbase : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.exp x) (1 / 2 : ℝ) 0 := by
        have := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (1 / 2 : ℝ)
        simpa using this
      refine hbase.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [OMA.S_mo_449875.p])
      dsimp [OMA.S_mo_449875.p]
      rw [abs_of_nonpos hx, neg_neg]
    have e1 : derivWithin OMA.S_mo_449875.p (Set.Ici 0) 0 = deriv OMA.S_mo_449875.p 0 :=
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    have e2 : derivWithin OMA.S_mo_449875.p (Set.Ici 0) 0 = -(1 / 2 : ℝ) :=
      hdR.derivWithin (uniqueDiffWithinAt_Ici 0)
    have e3 : derivWithin OMA.S_mo_449875.p (Set.Iic 0) 0 = deriv OMA.S_mo_449875.p 0 :=
      hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
    have e4 : derivWithin OMA.S_mo_449875.p (Set.Iic 0) 0 = (1 / 2 : ℝ) :=
      hdL.derivWithin (uniqueDiffWithinAt_Iic 0)
    linarith
  · intro φ hφ hsupp
    obtain ⟨R, hRpos, hRzero⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| → φ x = 0 ∧ deriv φ x = 0 ∧ deriv (deriv φ) x = 0 := by
      have hbc : Bornology.IsBounded (tsupport φ) := hsupp.isCompact.isBounded
      obtain ⟨R0, hR0⟩ := hbc.subset_ball 0
      refine ⟨max R0 0 + 1, by positivity, fun x hx => ?_⟩
      have hxout : ∀ y : ℝ, R0 < |y| → φ y = 0 := by
        intro y hy
        by_contra hne
        have hymem : y ∈ tsupport φ := subset_tsupport φ hne
        have hball := hR0 hymem
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
        linarith
      have hball : ∀ᶠ y in nhds x, φ y = 0 := by
        refine Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy => ?_⟩
        apply hxout
        rw [Real.dist_eq, abs_sub_comm] at hy
        have htri : |x| ≤ |y| + |x - y| := by
          have := abs_add_le y (x - y); simpa using this
        linarith [le_max_left R0 0]
      refine ⟨hxout x (by linarith [le_max_left R0 0]), ?_, ?_⟩
      · have heq := Filter.EventuallyEq.deriv_eq hball
        simpa using heq
      · have hball2 : ∀ᶠ y in nhds x, deriv φ y = 0 := by
          refine Metric.eventually_nhds_iff.mpr ⟨1 / 4, by norm_num, fun y hy => ?_⟩
          have hy3 : ∀ᶠ z in nhds y, φ z = 0 := by
            refine Metric.eventually_nhds_iff.mpr ⟨1 / 4, by norm_num, fun z hz => ?_⟩
            apply hxout
            rw [Real.dist_eq, abs_sub_comm] at hy hz
            have htri1 : |x| ≤ |y| + |x - y| := by have := abs_add_le y (x - y); simpa using this
            have htri2 : |y| ≤ |z| + |y - z| := by have := abs_add_le z (y - z); simpa using this
            linarith [le_max_left R0 0]
          have heq := Filter.EventuallyEq.deriv_eq hy3
          simpa using heq
        have heq2 := Filter.EventuallyEq.deriv_eq hball2
        simpa using heq2
    let g : ℝ → ℝ := fun x => ((1 / 2 : ℝ) * deriv (deriv φ) x + OMA.S_mo_449875.b x * deriv φ x) * OMA.S_mo_449875.p x
    have hg_zero' : ∀ x : ℝ, x ∉ Set.Ioc (-R) R → g x = 0 := by
      intro x hx
      have hge : R ≤ |x| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨_, h1, h2⟩ := hRzero x hge
      simp [g, h1, h2]
    have hg_eq : ∫ x : ℝ, g x = ∫ x in (-R)..R, g x := by
      rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero').symm
    let g₁ : ℝ → ℝ := fun x => ((1 / 2 : ℝ) * deriv (deriv φ) x + (1 / 2 : ℝ) * deriv φ x) * ((1 / 2 : ℝ) * Real.exp x)
    let g₂ : ℝ → ℝ := fun x => ((1 / 2 : ℝ) * deriv (deriv φ) x - (1 / 2 : ℝ) * deriv φ x) * ((1 / 2 : ℝ) * Real.exp (-x))
    let F₁ : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (deriv φ x * ((1 / 2 : ℝ) * Real.exp x))
    let F₂ : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (deriv φ x * ((1 / 2 : ℝ) * Real.exp (-x)))
    have hφ1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    have hφ1_diff : Differentiable ℝ (deriv φ) := hφ1.differentiable one_ne_zero
    have hφ2_cont : Continuous (deriv (deriv φ)) := hφ1.continuous_deriv le_rfl
    have hg1_cont : Continuous g₁ := by
      have : Continuous (deriv φ) := hφ1.continuous
      fun_prop
    have hg2_cont : Continuous g₂ := by
      have : Continuous (deriv φ) := hφ1.continuous
      fun_prop
    have hg_int1 : IntervalIntegrable g₁ volume (-R) 0 := hg1_cont.intervalIntegrable (-R) 0
    have hg_int2 : IntervalIntegrable g₂ volume 0 R := hg2_cont.intervalIntegrable 0 R
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp
    have hg_ae1 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-R) 0 → g x = g₁ x := by
      filter_upwards [hne0] with x hx0 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hxneg : x < 0 := lt_of_le_of_ne hx.2 hx0
      dsimp [g, g₁, OMA.S_mo_449875.b, OMA.S_mo_449875.p]
      rw [if_pos hxneg, abs_of_neg hxneg, neg_neg]
    have hg_ae2 : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 R → g x = g₂ x := by
      filter_upwards [hne0] with x hx0 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hxpos : 0 < x := hx.1
      have hnotlt : ¬ x < 0 := not_lt.mpr hxpos.le
      dsimp [g, g₂, OMA.S_mo_449875.b, OMA.S_mo_449875.p]
      rw [if_neg hnotlt, if_neg hxpos.ne', abs_of_pos hxpos]
      ring
    have hg_int_L : IntervalIntegrable g volume (-R) 0 :=
      hg_int1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hg_ae1] with x hx hmem; exact (hx hmem).symm))
    have hg_int_R : IntervalIntegrable g volume 0 R :=
      hg_int2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hg_ae2] with x hx hmem; exact (hx hmem).symm))
    have hL : ∫ x in (-R)..0, g x = F₁ 0 - F₁ (-R) := by
      rw [intervalIntegral.integral_congr_ae hg_ae1]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ?_) hg_int1
      have hd1 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x := (hφ1_diff x).hasDerivAt
      have hd2 : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.exp t) ((1 / 2 : ℝ) * Real.exp x) x :=
        (Real.hasDerivAt_exp x).const_mul (1 / 2 : ℝ)
      have hF1 : HasDerivAt F₁ (g₁ x) x := by
        have := (hd1.mul hd2).const_mul (1 / 2 : ℝ)
        rwa [show (1 / 2 : ℝ) * (deriv (deriv φ) x * ((1 / 2 : ℝ) * Real.exp x) +
            deriv φ x * ((1 / 2 : ℝ) * Real.exp x)) = g₁ x by dsimp [g₁]; ring] at this
      exact hF1
    have hR : ∫ x in 0..R, g x = F₂ R - F₂ 0 := by
      rw [intervalIntegral.integral_congr_ae hg_ae2]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => ?_) hg_int2
      have hd1 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x := (hφ1_diff x).hasDerivAt
      have hd2 : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.exp (-t))
          ((1 / 2 : ℝ) * (Real.exp (-x) * (-1))) x :=
        ((hasDerivAt_neg x).exp).const_mul (1 / 2 : ℝ)
      have hF2 : HasDerivAt F₂ (g₂ x) x := by
        have := (hd1.mul hd2).const_mul (1 / 2 : ℝ)
        rwa [show (1 / 2 : ℝ) * (deriv (deriv φ) x * ((1 / 2 : ℝ) * Real.exp (-x)) +
            deriv φ x * ((1 / 2 : ℝ) * (Real.exp (-x) * (-1)))) = g₂ x by dsimp [g₂]; ring] at this
      exact hF2
    have hphi_mR : deriv φ (-R) = 0 := (hRzero (-R) (by simp [abs_of_pos hRpos])).2.1
    have hphi_R : deriv φ R = 0 := (hRzero R (by simp [abs_of_pos hRpos])).2.1
    change ∫ x : ℝ, g x = 0
    rw [hg_eq, ← intervalIntegral.integral_add_adjacent_intervals hg_int_L hg_int_R, hL, hR]
    dsimp [F₁, F₂]
    rw [hphi_mR, hphi_R]
    simp
