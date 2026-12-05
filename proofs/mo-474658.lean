import OMAStatements.S_mo_474658
import Mathlib

/-!
The kernel is constant, so measurability and convergence are trivial. For a coupling, a.s. every
coupled kernel equals the bridge law, so the bridge law would charge only the point `B ω`; but the
bridge law has no atoms since its value at time 0 is a nondegenerate Gaussian.
-/

open Set Filter MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_474658.main := by
  intro _ _ _ _ hm μ₀ K
  let _ : MeasurableSpace (ProbabilityMeasure OMA.S_mo_474658.Paths) := borel _
  refine ⟨fun n => measurable_const, Filter.Eventually.of_forall (fun s => tendsto_const_nhds), ?_⟩
  rintro ⟨Ω, m, Q, hQ, Y, B, Kstar, _, _, _, hlaw, hconv⟩
  have h1 : ∀ n, ∀ᵐ ω ∂Q, Kstar n (fun i => Y ω i.val) = μ₀ := by
    intro n
    have hl : HasLaw (fun ω => Kstar n (fun i => Y ω i.val))
        (OMA.S_mo_474658.sampleLaw.map (fun _ => μ₀)) Q := hlaw n
    have hS : MeasurableSet ({μ₀}ᶜ : Set (ProbabilityMeasure OMA.S_mo_474658.Paths)) :=
      MeasurableSpace.measurableSet_generateFrom (isClosed_singleton (x := μ₀)).isOpen_compl
    have h0 : (OMA.S_mo_474658.sampleLaw.map (fun _ => μ₀) :
        Measure (ProbabilityMeasure OMA.S_mo_474658.Paths)) {μ₀}ᶜ = 0 := by
      rw [Measure.map_apply measurable_const hS]
      simp
    rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable hS] at h0
    rw [ae_iff]
    exact h0
  have h2 : ∀ᵐ ω ∂Q, ∀ k : ℕ, Tendsto (fun n => (Kstar n (fun i => Y ω i.val) :
      Measure OMA.S_mo_474658.Paths) {f | 1 / ((k : ℝ) + 1) < dist f (B ω)}) atTop (nhds 0) :=
    ae_all_iff.mpr (fun k => hconv _ (by positivity))
  obtain ⟨ω, hω1, hω2⟩ := ((ae_all_iff.mpr h1).and h2).exists
  have h3 : ∀ k : ℕ, (μ₀ : Measure OMA.S_mo_474658.Paths)
      {f | 1 / ((k : ℝ) + 1) < dist f (B ω)} = 0 := by
    intro k
    have h := hω2 k
    simp only [hω1] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have h4 : (μ₀ : Measure OMA.S_mo_474658.Paths) {B ω}ᶜ = 0 := by
    apply measure_mono_null _ (measure_iUnion_null h3)
    intro f hf
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hf)
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have h5 : (μ₀ : Measure OMA.S_mo_474658.Paths) {B ω} = 0 := by
    have hμ : (μ₀ : Measure OMA.S_mo_474658.Paths) =
        (gaussianReal 0 (1 / 4)).map OMA.S_mo_474658.bridgePath := rfl
    rw [hμ, Measure.map_apply hm (measurableSet_singleton _)]
    have hv : (1 / 4 : NNReal) ≠ 0 := by norm_num
    have h01 : (0 : unitInterval) < 1 := by
      show (0 : ℝ) < 1
      norm_num
    apply measure_mono_null _ (gaussianReal_absolutelyContinuous 0 hv
      (Real.volume_singleton (a := (B ω).val 0)))
    intro z hz
    have hz' : OMA.S_mo_474658.bridgePath z = B ω := hz
    rw [← hz']
    exact (if_pos h01).symm
  have h6 := measure_add_measure_compl (μ := (μ₀ : Measure OMA.S_mo_474658.Paths))
    (measurableSet_singleton (B ω))
  rw [h5, h4, measure_univ] at h6
  norm_num at h6
