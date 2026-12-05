import OMAStatements.S_mo_474658
import Mathlib

open Set Filter MeasureTheory ProbabilityTheory OMA.S_mo_474658
open scoped Topology NNReal ENNReal

theorem OMA.bridgePath_injective : Function.Injective bridgePath := by
  intro z z' h
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 : (0 : unitInterval) < 1 := by
    rw [← Subtype.coe_lt_coe]; simp
  simpa [bridgePath, h1] using h0

theorem OMA.solution : type_of% @OMA.S_mo_474658.main := by
  intro _ _ _ _ hm
  intro μ₀ K
  refine ⟨fun n => measurable_const, Filter.Eventually.of_forall fun s => tendsto_const_nhds, ?_⟩
  rintro ⟨Ω, m, Q, hQ, Y, B, Kstar, hY, hB, hKm, hK, hlim⟩
  have : IsProbabilityMeasure sampleLaw := by unfold sampleLaw; infer_instance
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1 / 4) (by norm_num)
  have hatom : ∀ b : Paths, (μ₀ : Measure Paths) {b} = 0 := by
    intro b
    have h0 : (μ₀ : Measure Paths) = Measure.map bridgePath (gaussianReal 0 (1 / 4)) := rfl
    rw [h0, Measure.map_apply hm (measurableSet_singleton b)]
    have hsub : (bridgePath ⁻¹' {b}).Subsingleton := by
      intro x hx y hy
      exact OMA.bridgePath_injective (hx.trans hy.symm)
    exact hsub.measure_zero _
  have h1 : ∀ n, ∀ᵐ ω ∂Q, Kstar n (fun i => Y ω i.val) = μ₀ := by
    intro n
    letI : MeasurableSpace (ProbabilityMeasure Paths) := borel _
    have hp : MeasurableSet {x : ProbabilityMeasure Paths | x ≠ μ₀} :=
      MeasurableSpace.measurableSet_generateFrom
        (show IsOpen {x : ProbabilityMeasure Paths | x ≠ μ₀} from isOpen_ne)
    have h2 := (hK n).measure_eq (p := fun x => x ≠ μ₀) hp
    have h0 : (fun s : ℕ → unitInterval => K n (fun i => s i.val)) = fun _ => μ₀ := rfl
    rw [h0, Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ hp] at h2
    rw [ae_iff]
    simpa using h2
  have h2 : ∀ k : ℕ, ∀ᵐ ω ∂Q, Tendsto (fun n => (Kstar n (fun i => Y ω i.val) : Measure Paths)
      {f | (1 : ℝ) / (k + 1) < dist f (B ω)}) atTop (𝓝 0) := fun k => hlim _ (by positivity)
  have h3 : ∀ᵐ ω ∂Q, False := by
    filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2] with ω hω1 hω2
    have hz : ∀ k : ℕ, (μ₀ : Measure Paths) {f | (1 : ℝ) / (k + 1) < dist f (B ω)} = 0 := by
      intro k
      have h4 := hω2 k
      simp only [hω1] at h4
      exact tendsto_nhds_unique tendsto_const_nhds h4
    have hcompl : (μ₀ : Measure Paths) {B ω}ᶜ = 0 := by
      have hsub : ({B ω}ᶜ : Set Paths) ⊆ ⋃ k : ℕ, {f | (1 : ℝ) / (k + 1) < dist f (B ω)} := by
        intro f hf
        have hpos : 0 < dist f (B ω) := dist_pos.mpr hf
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        exact mem_iUnion.mpr ⟨k, hk⟩
      exact measure_mono_null hsub (measure_iUnion_null hz)
    have huniv : (μ₀ : Measure Paths) univ = 0 := by
      rw [← union_compl_self {B ω}]
      exact measure_union_null (hatom _) hcompl
    simp at huniv
  obtain ⟨ω, hω⟩ := h3.exists
  exact hω
