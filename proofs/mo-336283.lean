import OMAStatements.S_mo_336283

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace OMA.S_mo_336283

private lemma measurableSet_ae_not_mem {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {S : Set (Ω × X)} (hS : MeasurableSet S) :
    MeasurableSet {ω : Ω | ∀ᵐ x ∂μ, (ω, x) ∉ S} := by
  let g : Ω × X → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  have hlint : Measurable (fun ω : Ω => ∫⁻ x, g (ω, x) ∂μ) := hg.lintegral_prod_right'
  have hset : {ω : Ω | ∀ᵐ x ∂μ, (ω, x) ∉ S} = (fun ω : Ω => ∫⁻ x, g (ω, x) ∂μ) ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    have hgω : Measurable (fun x : X => g (ω, x)) := hg.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_eq_zero_iff hgω]
    refine Filter.eventually_congr (Eventually.of_forall fun x => ?_)
    dsimp only [g]
    by_cases hx : (ω, x) ∈ S
    · simp [hx]
    · simp [hx]
  rw [hset]
  exact hlint (measurableSet_singleton 0)

private lemma solution_proof :
    ∀ {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
      (μ : Measure X) [SFinite μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
      (U : Ω → Lp ℝ 2 μ), Measurable[_, borel (Lp ℝ 2 μ)] U →
    (∃ u : Ω × X → ℝ, Measurable u ∧ ∀ ω, (fun x => u (ω, x)) =ᵐ[μ] U ω) ∧
    MeasurableSet {ω | ∀ᵐ x ∂μ, 0 ≤ U ω x} ∧
    ∀ c : ℝ, MeasurableSet {ω | ∀ᵐ x ∂μ, U ω x < c} := by
  intro Ω X _ _ μ _ _ U hU
  letI : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)
  haveI : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  have hU' : Measurable U := hU
  classical
  -- Step 1: Choose a dense sequence in `Lp ℝ 2 μ` and measurable representatives
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 2 μ)
  let rep : ℕ → X → ℝ := fun n => (Lp.aestronglyMeasurable (seq n)).mk (seq n)
  have hrep_meas : ∀ n : ℕ, Measurable (rep n) := fun n =>
    (Lp.aestronglyMeasurable (seq n)).stronglyMeasurable_mk.measurable
  have hrep_ae : ∀ n : ℕ, (seq n : X → ℝ) =ᵐ[μ] rep n := fun n =>
    (Lp.aestronglyMeasurable (seq n)).ae_eq_mk
  -- Step 2: Measurable index selection `idx k ω` with `dist (U ω) (seq (idx k ω)) < (1 / 2) ^ (k + 1)`
  have hex : ∀ (k : ℕ) (ω : Ω), ∃ n : ℕ, dist (U ω) (seq n) < (1 / 2 : ℝ) ^ (k + 1) := by
    intro k ω
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    exact Metric.denseRange_iff.mp hseq (U ω) ((1 / 2 : ℝ) ^ (k + 1)) hpos
  let idx : ℕ → Ω → ℕ := fun k ω => Nat.find (hex k ω)
  have hidx_spec : ∀ (k : ℕ) (ω : Ω), dist (U ω) (seq (idx k ω)) < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ω => Nat.find_spec (hex k ω)
  have hidx_meas : ∀ k : ℕ, Measurable (idx k) := by
    intro k s _
    have hsing : ∀ n : ℕ, MeasurableSet (idx k ⁻¹' {n}) := by
      intro n
      let r : ℝ := (1 / 2 : ℝ) ^ (k + 1)
      let B : ℕ → Set Ω := fun m => U ⁻¹' Metric.ball (seq m) r
      have hB : ∀ m : ℕ, MeasurableSet (B m) := fun m => hU' Metric.isOpen_ball.measurableSet
      have hpre : idx k ⁻¹' {n} = B n ∩ ⋂ m ∈ Finset.range n, (B m)ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Finset.mem_range, B, Metric.mem_ball, r, idx, Nat.find_eq_iff]
      rw [hpre]
      exact (hB n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun m _ => (hB m).compl)
    have hunion : idx k ⁻¹' s = ⋃ n ∈ s, idx k ⁻¹' {n} := by
      ext ω; simp
    rw [hunion]
    exact MeasurableSet.biUnion (Set.to_countable s) fun n _ => hsing n
  -- Step 3: Jointly measurable approximating sequence `F k (ω, x) = rep (idx k ω) x`
  let F : ℕ → Ω × X → ℝ := fun k p => rep (idx k p.1) p.2
  have hF_meas : ∀ k : ℕ, Measurable (F k) := by
    intro k s hs
    have hpre : F k ⁻¹' s = ⋃ n : ℕ, ((idx k ⁻¹' {n}) ×ˢ (rep n ⁻¹' s)) := by
      ext ⟨ω, x⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, F]
      constructor
      · intro h; exact ⟨idx k ω, rfl, h⟩
      · rintro ⟨n, rfl, h⟩; exact h
    rw [hpre]
    exact MeasurableSet.iUnion fun n =>
      (hidx_meas k (measurableSet_singleton n)).prod (hrep_meas n hs)
  -- Step 4: Pointwise `limsup` in `EReal` projected back to `ℝ`
  let u : Ω × X → ℝ := fun p => (Filter.limsup (fun k => (F k p : EReal)) atTop).toReal
  have hu_meas : Measurable u :=
    (Measurable.limsup fun k => measurable_coe_real_ereal.comp (hF_meas k)).ereal_toReal
  -- Step 5: For every `ω`, `u (ω, x) = U ω x` for `μ`-a.e. `x`
  have hu_ae : ∀ ω : Ω, (fun x => u (ω, x)) =ᵐ[μ] U ω := by
    intro ω
    let f : X → ℝ := (U ω : X → ℝ)
    let g : ℕ → X → ℝ := fun k x => F k (ω, x)
    have hterm_le : ∀ k : ℕ, ∫⁻ x, ‖g k x - f x‖ₑ ^ (2 : ℕ) ∂μ ≤ ((1 / 4 : ℝ≥0∞) ^ (k + 1)) := by
      intro k
      have hae_eq : (fun x => g k x - f x) =ᵐ[μ] (seq (idx k ω) - U ω : Lp ℝ 2 μ) := by
        filter_upwards [hrep_ae (idx k ω), Lp.coeFn_sub (seq (idx k ω)) (U ω)] with x hx1 hx2
        dsimp only [g, F, f]
        rw [hx2, Pi.sub_apply, hx1]
      have hl2_eq : ∫⁻ x, ‖g k x - f x‖ₑ ^ (2 : ℕ) ∂μ =
          (eLpNorm (seq (idx k ω) - U ω : Lp ℝ 2 μ) 2 μ) ^ (2 : ℕ) := by
        have h1 : (eLpNorm (fun x => g k x - f x) 2 μ) ^ (2 : ℕ) =
            (eLpNorm (seq (idx k ω) - U ω : Lp ℝ 2 μ) 2 μ) ^ (2 : ℕ) := by
          rw [eLpNorm_congr_ae hae_eq]
        rw [← h1, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [hl2_eq]
      have hdist_eq : eLpNorm (seq (idx k ω) - U ω : Lp ℝ 2 μ) 2 μ =
          ENNReal.ofReal (dist (U ω) (seq (idx k ω))) := by
        rw [dist_comm, dist_eq_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [hdist_eq]
      have hle : ENNReal.ofReal (dist (U ω) (seq (idx k ω))) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) :=
        ENNReal.ofReal_le_ofReal (le_of_lt (hidx_spec k ω))
      calc (ENNReal.ofReal (dist (U ω) (seq (idx k ω)))) ^ (2 : ℕ)
          ≤ (ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) ^ (2 : ℕ) := pow_le_pow_left' hle 2
        _ = (1 / 4 : ℝ≥0∞) ^ (k + 1) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm (k + 1) 2, pow_mul]
            have h14 : ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) := by norm_num
            rw [h14, ENNReal.ofReal_pow (by positivity)]
            congr 1
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hsum_meas : ∀ k : ℕ, AEMeasurable (fun x : X => ‖g k x - f x‖ₑ ^ (2 : ℕ)) μ := fun k =>
      (((hrep_meas (idx k ω)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (U ω))).enorm.pow_const 2)
    have hlint_tsum_lt : ∫⁻ x, (∑' k : ℕ, ‖g k x - f x‖ₑ ^ (2 : ℕ)) ∂μ < ⊤ := by
      rw [lintegral_tsum hsum_meas]
      have hgeo : ∑' k : ℕ, (1 / 4 : ℝ≥0∞) ^ (k + 1) < ⊤ := by
        have hle : (∑' k : ℕ, (1 / 4 : ℝ≥0∞) ^ (k + 1)) ≤ ∑' k : ℕ, (1 / 4 : ℝ≥0∞) ^ k :=
          ENNReal.tsum_le_tsum fun k => by
            rw [pow_succ]
            exact mul_le_of_le_one_right' (by norm_num)
        refine lt_of_le_of_lt hle ?_
        rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_lt_top.mpr (by norm_num)
      exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) hgeo
    have hae_fin : ∀ᵐ x ∂μ, (∑' k : ℕ, ‖g k x - f x‖ₑ ^ (2 : ℕ)) ≠ ⊤ := by
      filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hsum_meas) hlint_tsum_lt.ne] with x hx
      exact hx.ne
    filter_upwards [hae_fin] with x hx
    have htend_sq : Tendsto (fun k : ℕ => ‖g k x - f x‖ₑ ^ (2 : ℕ)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
    have htend_enorm : Tendsto (fun k : ℕ => ‖g k x - f x‖ₑ) atTop (𝓝 0) := by
      have hcont : Continuous (fun y : ℝ≥0∞ => y ^ (1 / 2 : ℝ)) := ENNReal.continuous_rpow_const
      have h1 := (hcont.tendsto 0).comp htend_sq
      simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      refine h1.congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have htend_real : Tendsto (fun k : ℕ => g k x) atTop (𝓝 (f x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hmem : Set.Iio (ENNReal.ofReal ε) ∈ 𝓝 (0 : ℝ≥0∞) :=
        Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)
      rcases Filter.eventually_atTop.mp (htend_enorm hmem) with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      have hlt : ‖g k x - f x‖ₑ < ENNReal.ofReal ε := hN k hk
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
      simpa [Real.dist_eq] using hlt
    have htend_ereal : Tendsto (fun k : ℕ => (F k (ω, x) : EReal)) atTop (𝓝 ((f x : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto (f x)).comp htend_real
    dsimp only [u]
    rw [htend_ereal.limsup_eq, EReal.toReal_coe]
  -- Step 6: Deduce both measurability statements from `u` via Tonelli
  refine ⟨⟨u, hu_meas, hu_ae⟩, ?_, ?_⟩
  · have heq : {ω | ∀ᵐ x ∂μ, 0 ≤ U ω x} = {ω | ∀ᵐ x ∂μ, (ω, x) ∉ {p : Ω × X | ¬ (0 ≤ u p)}} := by
      ext ω
      simp only [Set.mem_setOf_eq, not_not]
      exact Filter.eventually_congr (by
        filter_upwards [hu_ae ω] with x hx
        rw [hx])
    rw [heq]
    exact measurableSet_ae_not_mem μ (measurableSet_le measurable_const hu_meas).compl
  · intro c
    have heq : {ω | ∀ᵐ x ∂μ, U ω x < c} = {ω | ∀ᵐ x ∂μ, (ω, x) ∉ {p : Ω × X | ¬ (u p < c)}} := by
      ext ω
      simp only [Set.mem_setOf_eq, not_not]
      exact Filter.eventually_congr (by
        filter_upwards [hu_ae ω] with x hx
        rw [hx])
    rw [heq]
    exact measurableSet_ae_not_mem μ (measurableSet_lt hu_meas measurable_const).compl

end OMA.S_mo_336283

theorem OMA.solution : type_of% @OMA.S_mo_336283.main :=
  OMA.S_mo_336283.solution_proof
