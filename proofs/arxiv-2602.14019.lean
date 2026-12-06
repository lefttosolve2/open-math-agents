import OMAStatements.S_arxiv_2602_14019

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμhalf hA hB hC hD hf_cont _ hf_bound T hT
  have hμ12_pos : 0 < μ + 1 / 2 := by linarith
  have h12μ_pos : 0 < 1 / 2 - μ := by linarith
  let M : ℝ := A + C * (1 + T) ^ D
  let k : ℝ → ℝ := fun s => f s / (1 + s) ^ (1 / 2 - μ)
  have hk_cont : ContinuousOn k (Set.Ici 0) := by
    refine hf_cont.div ?_ ?_
    · exact (continuous_id.const_add (1 : ℝ)).continuousOn.rpow_const fun s hs =>
        Or.inl (by dsimp; linarith [Set.mem_Ici.mp hs])
    · intro s hs
      have h1s : 0 < 1 + s := by linarith [Set.mem_Ici.mp hs]
      exact (Real.rpow_pos_of_pos h1s _).ne'
  have hk_int : IntervalIntegrable k MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    exact hk_cont.mono Set.Icc_subset_Ici_self
  let g : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, k s
  let E : ℝ → ℝ := fun t => Real.exp (-(B / (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2)))
  let h : ℝ → ℝ := fun t => (M + B * g t) * E t
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive
      (hk_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).congr
      fun x hx => intervalIntegral.integral_of_le hx.1
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := by
    refine ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.mul continuousOn_const ?_))
    exact ((continuous_id.const_add (1 : ℝ)).continuousOn.rpow_const fun t ht =>
      Or.inl (by dsimp; linarith [ht.1]))
  have hh_cont : ContinuousOn h (Set.Icc 0 T) :=
    (continuousOn_const.add (continuousOn_const.mul hg_cont)).mul hE_cont
  have hh_deriv : ∀ t ∈ interior (Set.Icc 0 T),
      HasDerivAt h
        (B * k t * E t + (M + B * g t) * (E t * -(B / (1 + t) ^ (1 / 2 - μ)))) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have htT : t < T := ht.2
    have h1t : 0 < 1 + t := by linarith
    have hk_at : ContinuousAt k t := hk_cont.continuousAt (Ici_mem_nhds ht0)
    have hint_t : IntervalIntegrable k MeasureTheory.volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht0.le]
      exact hk_cont.mono Set.Icc_subset_Ici_self
    have hg_d : HasDerivAt g (k t) t :=
      intervalIntegral.integral_hasDerivAt_right hint_t
        ((hk_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht0) hk_at
    have hpow_d : HasDerivAt (fun x : ℝ => (1 + x) ^ (μ + 1 / 2))
        ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)) t := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      simpa using hlin.rpow_const (Or.inl h1t.ne')
    have harg_d : HasDerivAt (fun x : ℝ => -(B / (μ + 1 / 2) * (1 + x) ^ (μ + 1 / 2)))
        (-(B / (1 + t) ^ (1 / 2 - μ))) t := by
      have h1 : HasDerivAt (fun x : ℝ => -(B / (μ + 1 / 2) * (1 + x) ^ (μ + 1 / 2)))
          (-(B / (μ + 1 / 2) * ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)))) t :=
        (hpow_d.const_mul (B / (μ + 1 / 2))).neg
      have hrpow : (1 + t) ^ (μ + 1 / 2 - 1) = ((1 + t) ^ (1 / 2 - μ))⁻¹ := by
        rw [← Real.rpow_neg h1t.le]
        congr 1
        ring
      have heq : -(B / (μ + 1 / 2) * ((μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1))) =
          -(B / (1 + t) ^ (1 / 2 - μ)) := by
        rw [hrpow]
        field_simp [hμ12_pos.ne']
      rwa [heq] at h1
    have hE_d : HasDerivAt E (E t * -(B / (1 + t) ^ (1 / 2 - μ))) t := harg_d.exp
    have hM_d : HasDerivAt (fun x => M + B * g x) (B * k t) t :=
      (hg_d.const_mul B).const_add M
    exact hM_d.mul hE_d
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc 0 T)) :=
    fun t ht => (hh_deriv t ht).differentiableAt.differentiableWithinAt
  have hh_nonpos : ∀ t ∈ interior (Set.Icc 0 T), deriv h t ≤ 0 := by
    intro t ht
    rw [(hh_deriv t ht).deriv]
    rw [interior_Icc] at ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hrpow_pos : 0 < (1 + t) ^ (1 / 2 - μ) := Real.rpow_pos_of_pos h1t _
    have hE_pos : 0 < E t := Real.exp_pos _
    have hft : f t ≤ M + B * g t := by
      have hfb := hf_bound t ht.1.le
      have hC_le : C * (1 + t) ^ D ≤ C * (1 + T) ^ D := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) hD
      linarith
    have hfac : B * k t * E t + (M + B * g t) * (E t * -(B / (1 + t) ^ (1 / 2 - μ))) =
        (B / (1 + t) ^ (1 / 2 - μ) * E t) * (f t - (M + B * g t)) := by
      dsimp only [k]
      field_simp [hrpow_pos.ne']
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hanti : AntitoneOn h (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hh_cont hh_diff hh_nonpos
  have hT_le_0 : h T ≤ h 0 := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  have h0_le : h 0 ≤ M := by
    simp only [h, g, intervalIntegral.integral_same, mul_zero, add_zero, E, add_zero,
      Real.one_rpow, mul_one]
    have hle1 : Real.exp (-(B / (μ + 1 / 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [div_pos hB hμ12_pos]
    exact mul_le_of_le_one_right (by positivity) hle1
  have hT_le_M : (M + B * g T) * E T ≤ M := hT_le_0.trans h0_le
  have h_pos : 0 < Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) := Real.exp_pos _
  have hmul : M + B * g T ≤ Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) * M := by
    have hE_inv : E T = (Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)))⁻¹ := by
      simp only [E, Real.exp_neg]
    rw [hE_inv] at hT_le_M
    calc M + B * g T
        = ((M + B * g T) * (Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)))⁻¹) *
            Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) := by
          field_simp [h_pos.ne']
      _ ≤ M * Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) :=
          mul_le_mul_of_nonneg_right hT_le_M h_pos.le
      _ = Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) * M := mul_comm _ _
  exact (hf_bound T hT).trans (by dsimp only [M, g] at hmul; linarith [hmul])
