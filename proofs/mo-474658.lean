import OMAStatements.S_mo_474658

/-!
# Proof of MathOverflow 474658: Constant-Kernel Counterexample to Skorokhod Coupling

For `μ₀ := bridgeLaw hm` and the constant kernel sequence `K n _ := μ₀`:
1. Each `K n` is constant, hence measurable and satisfies `K n (s |_[0, n)) → μ₀` everywhere.
2. In any coupling `(Ω, Q, Y, B, Kstar)` matching `HasCoupling K μ₀`, pushing forward `Y` shows
   `Q.map (fun ω => Kstar n (fun i => Y ω i.val)) = sampleLaw.map (fun _ => μ₀)`, whose
   complement of `{μ₀}` has measure `0`, so `Kstar n (Y · |_[0, n)) = μ₀` `Q`-a.e. for all `n`.
3. Applying the coupling tail convergence for `ε_k = 1 / (k + 1)` across all `k : ℕ` yields some
   `ω : Ω` with `μ₀ {f | 1 / (k + 1) < dist f (B ω)} = 0` for every `k : ℕ`. Taking the
   countable union gives `μ₀ {B ω}ᶜ = 0` and hence `μ₀ {B ω} = 1`.
4. However `bridgePath` evaluates at `0 : unitInterval` to its real parameter `z`, so
   `bridgePath ⁻¹' {B ω} ⊆ {(B ω).1 0}`, forcing `μ₀ {B ω} ≤ gaussianReal 0 (1 / 4) {(B ω).1 0} = 0`,
   a contradiction.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

private lemma bridgePath_preimage_singleton (p : OMA.S_mo_474658.Paths) :
    OMA.S_mo_474658.bridgePath ⁻¹' ({p} : Set OMA.S_mo_474658.Paths) ⊆ {(p.1 0 : ℝ)} := by
  intro z hz
  have h1 : OMA.S_mo_474658.bridgePath z = p := hz
  have h2 := congrArg (fun q : OMA.S_mo_474658.Paths => q.1 (0 : unitInterval)) h1
  have h0lt : (0 : unitInterval) < 1 := zero_lt_one
  change (if (0 : unitInterval) < 1 then z else 0) = p.1 0 at h2
  rw [if_pos h0lt] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_474658.main := by
  intro _ _ _ _ hm μ₀ K
  refine ⟨fun n => measurable_const, Filter.Eventually.of_forall fun _ => tendsto_const_nhds, ?_⟩
  rintro ⟨Ω, m, Q, hQ, Y, B, Kstar, _, _, hKstar_meas, hLawK, hconv⟩
  let : MeasurableSpace (ProbabilityMeasure OMA.S_mo_474658.Paths) := borel _
  have : BorelSpace (ProbabilityMeasure OMA.S_mo_474658.Paths) := ⟨rfl⟩
  have h_ae_K : ∀ n : ℕ, ∀ᵐ ω ∂Q, Kstar n (fun i => Y ω i.val) = μ₀ := by
    intro n
    have hmap : Q.map (fun ω => Kstar n (fun i => Y ω i.val)) =
        OMA.S_mo_474658.sampleLaw.map (fun s => K n (fun i => s i.val)) :=
      (hLawK n).map_eq
    have hμ₀_meas : MeasurableSet ({μ₀} : Set (ProbabilityMeasure OMA.S_mo_474658.Paths)) :=
      isClosed_singleton.measurableSet
    have hnull : Q {ω | Kstar n (fun i => Y ω i.val) ≠ μ₀} = 0 := by
      have hpre : {ω | Kstar n (fun i => Y ω i.val) ≠ μ₀} =
          (fun ω => Kstar n (fun i => Y ω i.val)) ⁻¹' ({μ₀}ᶜ) := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hLawK n).aemeasurable hμ₀_meas.compl, hmap,
        Measure.map_apply measurable_const hμ₀_meas.compl]
      have hemp : (fun s : ℕ → unitInterval => K n (fun i => s i.val)) ⁻¹' ({μ₀}ᶜ) = ∅ := by
        ext s; simp [K]
      rw [hemp, measure_empty]
    exact ae_iff.mpr (by simpa using hnull)
  have h_ae_conv : ∀ k : ℕ, ∀ᵐ ω ∂Q,
      Tendsto (fun n => (Kstar n (fun i => Y ω i.val) : Measure OMA.S_mo_474658.Paths)
        {f | (1 : ℝ) / ((k : ℝ) + 1) < dist f (B ω)}) atTop (𝓝 0) :=
    fun k => hconv (1 / ((k : ℝ) + 1)) (by positivity)
  have h_ae_all : ∀ᵐ ω ∂Q, (∀ n : ℕ, Kstar n (fun i => Y ω i.val) = μ₀) ∧
      ∀ k : ℕ, Tendsto (fun n => (Kstar n (fun i => Y ω i.val) : Measure OMA.S_mo_474658.Paths)
        {f | (1 : ℝ) / ((k : ℝ) + 1) < dist f (B ω)}) atTop (𝓝 0) :=
    (ae_all_iff.mpr h_ae_K).and (ae_all_iff.mpr h_ae_conv)
  rcases h_ae_all.exists with ⟨ω, hω_K, hω_conv⟩
  have h_ball_null : ∀ k : ℕ,
      (μ₀ : Measure OMA.S_mo_474658.Paths) {f | (1 : ℝ) / ((k : ℝ) + 1) < dist f (B ω)} = 0 := by
    intro k
    have ht := hω_conv k
    have hconst : (fun n => (Kstar n (fun i => Y ω i.val) : Measure OMA.S_mo_474658.Paths)
        {f | (1 : ℝ) / ((k : ℝ) + 1) < dist f (B ω)}) =
        fun _ => (μ₀ : Measure OMA.S_mo_474658.Paths)
          {f | (1 : ℝ) / ((k : ℝ) + 1) < dist f (B ω)} := by
      ext n; rw [hω_K n]
    rw [hconst] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds).symm
  have hcompl_eq : ({B ω}ᶜ : Set OMA.S_mo_474658.Paths) =
      ⋃ k : ℕ, {f | (1 : ℝ) / ((k : ℝ) + 1) < dist f (B ω)} := by
    ext f
    simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion]
    constructor
    · intro hf
      exact exists_nat_one_div_lt (dist_pos.mpr hf)
    · rintro ⟨k, hk⟩
      exact dist_pos.mp (lt_trans (by positivity) hk)
  have hcompl_null : (μ₀ : Measure OMA.S_mo_474658.Paths) ({B ω}ᶜ) = 0 := by
    rw [hcompl_eq]
    exact measure_iUnion_null h_ball_null
  have hsing_one : (μ₀ : Measure OMA.S_mo_474658.Paths) {B ω} = 1 := by
    have hsum := measure_add_measure_compl (measurableSet_singleton (B ω)) (μ := (μ₀ : Measure OMA.S_mo_474658.Paths))
    rw [hcompl_null, add_zero, measure_univ] at hsum
    exact hsum
  have hsing_zero : (μ₀ : Measure OMA.S_mo_474658.Paths) {B ω} = 0 := by
    have hcoe : (μ₀ : Measure OMA.S_mo_474658.Paths) =
        (gaussianReal 0 (1 / 4 : ℝ≥0)).map OMA.S_mo_474658.bridgePath := rfl
    rw [hcoe, Measure.map_apply hm (measurableSet_singleton (B ω))]
    refine measure_mono_null (bridgePath_preimage_singleton (B ω)) ?_
    have hne : ((1 / 4 : ℝ≥0)) ≠ 0 := by norm_num
    rw [gaussianReal_of_var_ne_zero 0 hne]
    exact measure_singleton _
  rw [hsing_one] at hsing_zero
  exact one_ne_zero hsing_zero
