import OMAStatements.S_mo_478684

open Filter MeasureTheory Set Topology OMA.S_mo_478684
open scoped ENNReal NNReal

private theorem positiveExitTime {X Ω : Type*} [MetricSpace X] [MeasurableSpace Ω]
    [MeasurableSpace (OnePoint X)]
    {P : OnePoint X → Measure Ω} {Z : ℝ≥0∞ → Ω → OnePoint X}
    {F : OnePoint X → ℝ≥0 → MeasurableSpace Ω}
    (hHunt : HuntFamily P Z F) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∀ᵐ ω ∂P (x : OnePoint X), ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ exitTime Z U ω := by
  let V := (fun y : X => (y : OnePoint X)) '' U
  have hopen : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap U hU
  have hxV : (x : OnePoint X) ∈ V := mem_image_of_mem _ hx
  filter_upwards [hHunt.startsAt (x : OnePoint X), hHunt.rightContinuous (x : OnePoint X)]
    with ω hstart hright
  have hzero : Tendsto (fun t : ℝ≥0 => Z t ω) (𝓝 0) (𝓝 (x : OnePoint X)) := by
    have h := hright 0
    have huniv : Ici (0 : ℝ≥0) = univ := by ext t; simp
    simpa only [ContinuousWithinAt, huniv, nhdsWithin_univ, ENNReal.coe_zero, hstart] using h
  have hstay : ∀ᶠ t : ℝ≥0 in 𝓝 0, Z t ω ∈ V := hzero (hopen.mem_nhds hxV)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hstay
  refine ⟨δ, hδ, le_sInf ?_⟩
  intro t ht
  by_contra! hlt
  have htTop : t ≠ ⊤ := (hlt.trans_le le_top).ne
  have htReal : (t.toNNReal : ℝ) < δ :=
    ENNReal.coe_lt_ofReal.mp (by simpa only [ENNReal.coe_toNNReal htTop] using hlt)
  have hdist : dist t.toNNReal 0 < δ := by
    change dist (t.toNNReal : ℝ) 0 < δ
    simpa [Real.dist_eq, abs_of_nonneg t.toNNReal.coe_nonneg] using htReal
  exact ht (by simpa only [ENNReal.coe_toNNReal htTop] using hnear hdist)

private theorem positiveSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : Ω → ℝ≥0∞)
    (hτ : ∀ᵐ ω ∂P, ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ τ ω) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < (P {ω | ENNReal.ofReal δ < τ ω}).toReal := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let A (n : ℕ) : Set Ω := {ω | ENNReal.ofReal (δ n) < τ ω}
  have hcover : ∀ᵐ ω ∂P, ω ∈ ⋃ n, A n := by
    filter_upwards [hτ] with ω hω
    obtain ⟨r, hr, hτr⟩ := hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact mem_iUnion.mpr ⟨n, ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hn).trans_le hτr⟩
  have hmass : ∃ n, P (A n) ≠ 0 := by
    by_contra! h
    have hnull : P (⋃ n, A n) = 0 := measure_iUnion_null h
    have houtside : ∀ᵐ ω ∂P, ω ∉ ⋃ n, A n :=
      compl_mem_ae_iff.mpr hnull
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hcover, houtside] with ω hω hnω using hnω hω
    simp [ae_iff] at hfalse
  obtain ⟨n, hn⟩ := hmass
  have hδ : 0 < δ n := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  exact ⟨δ n, hδ, ENNReal.toReal_pos hn (measure_ne_top P _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_478684.main := by
  intro X Ω _ _ _ _ _ _ _ _ μ _ _ D E S P Z F p α β Φ U _ _ hHunt _ hBounds hU _ x hx C
  let Q := P (x : OnePoint X)
  have : IsProbabilityMeasure Q := hHunt.probability (x : OnePoint X)
  let τ := exitTime Z U
  obtain ⟨δ, hδ, hsurvive⟩ := positiveSurvival Q τ (positiveExitTime hHunt hU hx)
  let A (s : ℝ) : Set Ω := {ω | ENNReal.ofReal s < τ ω}
  let a := (Q (A δ)).toReal
  have ha : 0 < a := hsurvive
  have hβ : 0 < β := zero_lt_one.trans hBounds.2.1
  have hpow : Tendsto (fun ε : ℝ => ε ^ β) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto
    rw [Real.zero_rpow hβ.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ β < δ := (tendsto_order.mp hpow).2 δ hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hbounds : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ^ β * Real.log a ≤ ε ^ β * Real.log (Q (A (ε ^ β))).toReal ∧
        ε ^ β * Real.log (Q (A (ε ^ β))).toReal ≤ 0 := by
    filter_upwards [hsmall, hpos] with ε hε hεpos
    have hmon : a ≤ (Q (A (ε ^ β))).toReal :=
      ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono fun _ hw =>
        (ENNReal.ofReal_le_ofReal hε.le).trans_lt hw)
    have hle : (Q (A (ε ^ β))).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Q) (s := A (ε ^ β)))
    have hp : 0 ≤ ε ^ β := (Real.rpow_pos_of_pos hεpos β).le
    exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log ha hmon) hp,
      mul_nonpos_of_nonneg_of_nonpos hp (Real.log_nonpos (ha.le.trans hmon) hle)⟩
  have hlim : Tendsto (fun ε : ℝ => ε ^ β * Real.log (Q (A (ε ^ β))).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have hlower : Tendsto (fun ε : ℝ => ε ^ β * Real.log a) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  change Tendsto (fun ε : ℝ => ε ^ β * Real.log (Q (A (ε ^ β))).toReal)
    (𝓝[>] 0) (𝓝 (-C)) ↔ C = 0
  constructor
  · intro h
    exact neg_eq_zero.mp (tendsto_nhds_unique h hlim)
  · rintro rfl
    simpa only [neg_zero] using hlim
