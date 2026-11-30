import OMAStatements.S_mo_429987

-- Credit: @faddat

open MeasureTheory Set

/-- Core argument for a kernel that is continuous on all of `ℝ`. -/
theorem OMA.volterra_core (k : ℝ → ℝ) (hk : Continuous k) (x0 : ℝ)
    (hx0 : x0 ∈ Icc (0 : ℝ) 1) (hkx0 : k x0 ≠ 0)
    (T : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hT : ∀ f : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
        T f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x => ∫ s in (0 : ℝ)..x, k (x - s) * f s)
    (hN : ContinuousLinearMap.adjoint T * T = T * ContinuousLinearMap.adjoint T) : False := by
  -- Step A: a consequence of normality
  have hA : ∀ f g : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)),
      inner ℝ f (T g) ≤ ‖T f‖ * ‖g‖ := by
    intro f g
    have e : T (ContinuousLinearMap.adjoint T f) = ContinuousLinearMap.adjoint T (T f) := by
      have := congrArg (fun S => S f) hN
      simpa using this.symm
    have h1 : ‖ContinuousLinearMap.adjoint T f‖ ^ 2 = ‖T f‖ ^ 2 := by
      calc ‖ContinuousLinearMap.adjoint T f‖ ^ 2
          = inner ℝ (ContinuousLinearMap.adjoint T f) (ContinuousLinearMap.adjoint T f) :=
            (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ f (T (ContinuousLinearMap.adjoint T f)) :=
            ContinuousLinearMap.adjoint_inner_left T _ _
        _ = inner ℝ f (ContinuousLinearMap.adjoint T (T f)) := by rw [e]
        _ = inner ℝ (T f) (T f) := ContinuousLinearMap.adjoint_inner_right T _ _
        _ = ‖T f‖ ^ 2 := real_inner_self_eq_norm_sq _
    have h2 : ‖ContinuousLinearMap.adjoint T f‖ = ‖T f‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
    calc inner ℝ f (T g) = inner ℝ (ContinuousLinearMap.adjoint T f) g :=
          (ContinuousLinearMap.adjoint_inner_left T g f).symm
      _ ≤ ‖ContinuousLinearMap.adjoint T f‖ * ‖g‖ := real_inner_le_norm _ _
      _ = ‖T f‖ * ‖g‖ := by rw [h2]
  -- Step B: a bound for k on [0,1]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hk.continuousOn (s := Icc (0 : ℝ) 1))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  -- the test function g(s) = k (1 - s)
  have hg0c : Continuous (fun s : ℝ => k (1 - s)) := by fun_prop
  have hg0 : MemLp (fun s : ℝ => k (1 - s)) 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
    MemLp.of_bound hg0c.aestronglyMeasurable M
      (ae_restrict_of_forall_mem measurableSet_Icc
        (fun s hs => hM (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
  have hgae : hg0.toLp (fun s : ℝ => k (1 - s)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (fun s : ℝ => k (1 - s)) := MemLp.coeFn_toLp hg0
  -- G x = (T g)(x)
  have hGc : Continuous (fun x : ℝ => ∫ s in (0 : ℝ)..x, k (x - s) * k (1 - s)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x s => k (x - s) * k (1 - s)) ?_ continuous_id
    show Continuous (fun p : ℝ × ℝ => k (p.1 - p.2) * k (1 - p.2))
    fun_prop
  have hTg : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      T (hg0.toLp (fun s : ℝ => k (1 - s))) x = ∫ s in (0 : ℝ)..x, k (x - s) * k (1 - s) := by
    filter_upwards [hT (hg0.toLp (fun s : ℝ => k (1 - s))), ae_restrict_mem measurableSet_Icc]
      with x hx hxm
    rw [hx]
    apply intervalIntegral.integral_congr_ae
    have h3 : ∀ᵐ s ∂(volume.restrict (Ioc 0 x)),
        hg0.toLp (fun s : ℝ => k (1 - s)) s = k (1 - s) :=
      ae_restrict_of_ae_restrict_of_subset
              (show Ioc 0 x ⊆ Icc (0 : ℝ) 1 from fun s hs => ⟨hs.1.le, hs.2.trans hxm.2⟩) hgae
    rw [uIoc_of_le hxm.1]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h3] with s hs hsm
    rw [hs hsm]
  -- K = G 1 > 0
  have hsqc : Continuous (fun s : ℝ => (k (1 - s)) ^ 2) := by fun_prop
  have hK : 0 < ∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s) := by
    have e : (∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) = ∫ s in (0 : ℝ)..1, (k (1 - s)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [sq]
    rw [e, intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (fun s => sq_nonneg _)) (hsqc.intervalIntegrable _ _)]
    refine ⟨zero_lt_one, ?_⟩
    have hopen : IsOpen (Function.support (fun s : ℝ => (k (1 - s)) ^ 2) ∩ Ioo 0 1) :=
      hsqc.isOpen_support.inter isOpen_Ioo
    have hne : (Function.support (fun s : ℝ => (k (1 - s)) ^ 2) ∩ Ioo 0 1).Nonempty := by
      have hmem : (1 - x0) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num)]
        exact ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
      have hsup : (1 - x0) ∈ Function.support (fun s : ℝ => (k (1 - s)) ^ 2) := by
        simp [Function.mem_support, hkx0]
      exact mem_closure_iff.1 hmem _ hsqc.isOpen_support hsup
    exact lt_of_lt_of_le (hopen.measure_pos volume hne)
      (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))
  -- lower bound near 1
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ y : ℝ, dist y 1 < δ →
      (∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2 < ∫ s in (0 : ℝ)..y, k (y - s) * k (1 - s) := by
    have := hGc.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hK))
    exact Metric.eventually_nhds_iff.1 this
  -- main estimate for each small ε
  have hmain : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε < δ →
      (ε * ((∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2)) ^ 2 ≤
        (ε * (M ^ 2 * ε ^ 2)) * ‖hg0.toLp (fun s : ℝ => k (1 - s))‖ ^ 2 := by
    intro ε hε hε1 hεδ
    have hSsub : Icc (1 - ε) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
    have hvolS : volume.real (Icc (1 - ε) 1) = ε := by
      simp [Measure.real, Real.volume_Icc, hε.le]
    have hμS : (volume.restrict (Icc (0 : ℝ) 1)).real (Icc (1 - ε) 1) = ε := by
      rw [Measure.real, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hSsub]
      exact hvolS
    have hμfin : (volume.restrict (Icc (0 : ℝ) 1)) (Icc (1 - ε) 1) ≠ ⊤ := measure_ne_top _ _
    -- lower bound for the inner product
    have hlow : ε * ((∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2) ≤
        inner ℝ (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ))
          (T (hg0.toLp (fun s : ℝ => k (1 - s)))) := by
      rw [L2.inner_indicatorConstLp_one]
      have e1 : (∫ x in Icc (1 - ε) 1, T (hg0.toLp (fun s : ℝ => k (1 - s))) x
          ∂(volume.restrict (Icc (0 : ℝ) 1))) =
          ∫ x in Icc (1 - ε) 1, (∫ s in (0 : ℝ)..x, k (x - s) * k (1 - s))
            ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
        setIntegral_congr_ae measurableSet_Icc (hTg.mono fun x hx _ => hx)
      rw [e1, Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hSsub]
      have e2 : ε * ((∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2) =
          ∫ _x in Icc (1 - ε) 1, (∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2 := by
        rw [setIntegral_const, hvolS, smul_eq_mul]
      rw [e2]
      refine setIntegral_mono_on (integrableOn_const (by simp)) hGc.integrableOn_Icc
        measurableSet_Icc ?_
      intro x hx
      refine (hδG x ?_).le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    -- upper bound for the norm of T applied to the indicator
    have hup : ‖T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ))‖ ^ 2 ≤ ε * (M ^ 2 * ε ^ 2) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hpt : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
          inner ℝ (T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ)) x)
            (T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ)) x) ≤
          (Icc (1 - ε) 1).indicator (fun _ => M ^ 2 * ε ^ 2) x := by
        filter_upwards [hT (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ)),
          ae_restrict_mem measurableSet_Icc] with x hx hxm
        rw [real_inner_self_eq_norm_sq, hx, Real.norm_eq_abs]
        have hI : (∫ s in (0 : ℝ)..x, k (x - s) *
            (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ) :
              Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) s) =
            ∫ s in Ioc 0 x ∩ Icc (1 - ε) 1, k (x - s) := by
          rw [intervalIntegral.integral_of_le hxm.1, ← setIntegral_indicator measurableSet_Icc]
          apply integral_congr_ae
          have h3 : ∀ᵐ s ∂(volume.restrict (Ioc 0 x)),
              (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ) :
                Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) s =
              (Icc (1 - ε) 1).indicator (fun _ => (1 : ℝ)) s :=
            ae_restrict_of_ae_restrict_of_subset
              (show Ioc 0 x ⊆ Icc (0 : ℝ) 1 from fun s hs => ⟨hs.1.le, hs.2.trans hxm.2⟩)
              indicatorConstLp_coeFn
          filter_upwards [h3] with s hs
          rw [hs]
          by_cases hsS : s ∈ Icc (1 - ε) 1
          · simp [indicator_of_mem hsS]
          · simp [indicator_of_notMem hsS]
        rw [hI]
        have hbd : |∫ s in Ioc 0 x ∩ Icc (1 - ε) 1, k (x - s)| ≤
            M * volume.real (Ioc 0 x ∩ Icc (1 - ε) 1) := by
          rw [← Real.norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const
            ((measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top) ?_
          intro s hs
          exact hM (x - s) ⟨by linarith [hs.1.2], by linarith [hs.1.1, hxm.2]⟩
        by_cases hxS : x ∈ Icc (1 - ε) 1
        · rw [indicator_of_mem hxS]
          have hv : volume.real (Ioc 0 x ∩ Icc (1 - ε) 1) ≤ ε := by
            calc volume.real (Ioc 0 x ∩ Icc (1 - ε) 1) ≤ volume.real (Icc (1 - ε) 1) :=
                  measureReal_mono inter_subset_right (by simp)
              _ = ε := hvolS
          have hle : |∫ s in Ioc 0 x ∩ Icc (1 - ε) 1, k (x - s)| ≤ M * ε :=
            hbd.trans (mul_le_mul_of_nonneg_left hv hM0)
          calc |∫ s in Ioc 0 x ∩ Icc (1 - ε) 1, k (x - s)| ^ 2 ≤ (M * ε) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ = M ^ 2 * ε ^ 2 := by ring
        · rw [indicator_of_notMem hxS]
          have hempty : Ioc 0 x ∩ Icc (1 - ε) 1 = ∅ := by
            ext s
            simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_empty_iff_false, iff_false]
            intro ⟨h1, h2⟩
            exact hxS ⟨by linarith [h1.2, h2.1], hxm.2⟩
          rw [hempty]
          simp
      calc (∫ x, inner ℝ (T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ)) x)
              (T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ)) x)
              ∂(volume.restrict (Icc (0 : ℝ) 1)))
          ≤ ∫ x, (Icc (1 - ε) 1).indicator (fun _ => M ^ 2 * ε ^ 2) x
              ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
            integral_mono_ae (L2.integrable_inner _ _)
              ((integrable_const _).indicator measurableSet_Icc) hpt
        _ = ε * (M ^ 2 * ε ^ 2) := by
            rw [integral_indicator_const _ measurableSet_Icc, hμS, smul_eq_mul]
    have h5 := hA (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ))
      (hg0.toLp (fun s : ℝ => k (1 - s)))
    have h6 : ε * ((∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2) ≤
        ‖T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ))‖ *
          ‖hg0.toLp (fun s : ℝ => k (1 - s))‖ := hlow.trans h5
    have h7 : 0 ≤ ε * ((∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2) := by positivity
    calc (ε * ((∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) / 2)) ^ 2
        ≤ (‖T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ))‖ *
            ‖hg0.toLp (fun s : ℝ => k (1 - s))‖) ^ 2 := pow_le_pow_left₀ h7 h6 2
      _ = ‖T (indicatorConstLp 2 measurableSet_Icc hμfin (1 : ℝ))‖ ^ 2 *
            ‖hg0.toLp (fun s : ℝ => k (1 - s))‖ ^ 2 := by ring
      _ ≤ (ε * (M ^ 2 * ε ^ 2)) * ‖hg0.toLp (fun s : ℝ => k (1 - s))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hup (sq_nonneg _)
  -- choose ε small
  generalize (∫ s in (0 : ℝ)..1, k (1 - s) * k (1 - s)) = K at hK hmain
  generalize ‖hg0.toLp (fun s : ℝ => k (1 - s))‖ = N at hmain
  have hC : 0 ≤ M ^ 2 * N ^ 2 := by positivity
  have hq : 0 < K ^ 2 / (8 * (M ^ 2 * N ^ 2 + 1)) := by positivity
  have hεpos : 0 < min (δ / 2) (min 1 (K ^ 2 / (8 * (M ^ 2 * N ^ 2 + 1)))) :=
    lt_min (by linarith) (lt_min one_pos hq)
  have hε1 : min (δ / 2) (min 1 (K ^ 2 / (8 * (M ^ 2 * N ^ 2 + 1)))) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : min (δ / 2) (min 1 (K ^ 2 / (8 * (M ^ 2 * N ^ 2 + 1)))) < δ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεq : min (δ / 2) (min 1 (K ^ 2 / (8 * (M ^ 2 * N ^ 2 + 1)))) ≤
      K ^ 2 / (8 * (M ^ 2 * N ^ 2 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hm := hmain _ hεpos hε1 hεδ
  generalize min (δ / 2) (min 1 (K ^ 2 / (8 * (M ^ 2 * N ^ 2 + 1)))) = ε at hεpos hεq hm
  have h8 : ε * (8 * (M ^ 2 * N ^ 2 + 1)) ≤ K ^ 2 := (le_div_iff₀ (by positivity)).1 hεq
  have h9 : K ^ 2 / 4 ≤ M ^ 2 * N ^ 2 * ε := by
    by_contra hcon
    have := mul_pos (pow_pos hεpos 2) (sub_pos.2 (not_le.1 hcon))
    nlinarith
  have hK2 : 0 < K ^ 2 := by positivity
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429987.main) := by
  rintro ⟨k, hk, ⟨x0, hx0, hkx0⟩, T, hT, hN⟩
  have hcont : ContinuousOn k (Icc (0 : ℝ) 1) := (hk 0).continuousOn
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hkc : Continuous (IccExtend h01 (domRestrict (Icc (0 : ℝ) 1) k)) :=
    (continuousOn_iff_continuous_domRestrict.1 hcont).Icc_extend'
  have hkeq : ∀ x ∈ Icc (0 : ℝ) 1, IccExtend h01 (domRestrict (Icc (0 : ℝ) 1) k) x = k x :=
    fun x hx => IccExtend_of_mem h01 _ hx
  refine OMA.volterra_core (IccExtend h01 (domRestrict (Icc (0 : ℝ) 1) k)) hkc x0 hx0
    (by rw [hkeq x0 hx0]; exact hkx0) T ?_ hN
  intro f
  filter_upwards [hT f, ae_restrict_mem measurableSet_Icc] with x hx hxm
  rw [hx]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hxm.1] at hs
  simp only
  rw [hkeq (x - s) ⟨by linarith [hs.2], by linarith [hs.1, hxm.2]⟩]
