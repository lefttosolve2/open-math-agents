import OMAStatements.S_mo_150760
import Mathlib

namespace OMA.MO150760

open MeasureTheory Filter Topology OMA.S_mo_150760

lemma integrable_of_bdd {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : IsBddMeas f) : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)

lemma partA (E : Type) [MeasurableSpace E] (κ : ProbabilityTheory.Kernel E E)
    [ProbabilityTheory.IsMarkovKernel κ] :
    IsMarkovOperator (fun (f : E → ℝ) (x : E) => ∫ y, f y ∂(κ x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hm, C, hC⟩ := hf
    refine ⟨(hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable, C, fun x => ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := κ x) (f := f) (C := C)
      (Eventually.of_forall hC)
    simpa using h
  · intro f g hf hg
    funext x
    exact integral_add (integrable_of_bdd (κ x) hf) (integrable_of_bdd (κ x) hg)
  · intro c f _
    funext x
    exact integral_smul c f
  · funext x
    simp
  · intro f _ h0 x
    exact integral_nonneg h0

/-- The limit along a fixed non-principal ultrafilter on `ℕ`. -/
noncomputable def L (f : ℕ → ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) f

lemma tendsto_L {f : ℕ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 (L f)) := by
  have hK : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  have hle : ((hyperfilter ℕ).map f : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    have hmem : f ⁻¹' Set.Icc (-C) C ∈ (hyperfilter ℕ : Filter ℕ) :=
      Filter.univ_mem' (fun n => abs_le.mp (hC n))
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact hmem
  obtain ⟨x, _, hx⟩ := hK.ultrafilter_le_nhds _ hle
  have ht : Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 x) := hx
  have : L f = x := ht.limUnder_eq
  rw [this]
  exact ht

lemma L_eq {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f (hyperfilter ℕ : Filter ℕ) (𝓝 a)) : L f = a :=
  h.limUnder_eq

lemma partB_op : IsMarkovOperator (fun (f : ℕ → ℝ) (_ : ℕ) => L f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f _
    exact ⟨measurable_const, |L f|, fun _ => le_rfl⟩
  · intro f g hf hg
    obtain ⟨_, C, hC⟩ := hf
    obtain ⟨_, D, hD⟩ := hg
    funext x
    exact L_eq ((tendsto_L hC).add (tendsto_L hD))
  · intro c f hf
    obtain ⟨_, C, hC⟩ := hf
    funext x
    exact L_eq ((tendsto_L hC).const_smul c)
  · funext x
    exact L_eq tendsto_const_nhds
  · intro f hf h0 x
    obtain ⟨_, C, hC⟩ := hf
    exact ge_of_tendsto' (tendsto_L hC) h0

lemma L_single (n : ℕ) : L (fun k => if k = n then (1 : ℝ) else 0) = 0 := by
  apply L_eq
  have hcof : Tendsto (fun k : ℕ => if k = n then (1 : ℝ) else 0) cofinite (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    have : ({n}ᶜ : Set ℕ) ∈ (cofinite : Filter ℕ) := (Set.finite_singleton n).compl_mem_cofinite
    filter_upwards [this] with k hk
    have : k ≠ n := hk
    simp [this]
  exact hcof.mono_left hyperfilter_le_cofinite

lemma partB_not : ¬ ∃ κ : ProbabilityTheory.Kernel ℕ ℕ,
    ProbabilityTheory.IsMarkovKernel κ ∧ GeneratedBy (fun (f : ℕ → ℝ) (_ : ℕ) => L f) κ := by
  rintro ⟨κ, hκ, hgen⟩
  have hp : IsProbabilityMeasure (κ 0) := hκ.isProbabilityMeasure 0
  have hsingle : ∀ n : ℕ, κ 0 {n} = 0 := by
    intro n
    have hb : IsBddMeas (fun k : ℕ => if k = n then (1 : ℝ) else 0) := by
      refine ⟨Measurable.of_discrete, 1, fun k => ?_⟩
      by_cases h : k = n <;> simp [h]
    have h1 := hgen _ hb 0
    simp only [L_single] at h1
    have h2 : ∫ y, (if y = n then (1 : ℝ) else 0) ∂(κ 0) = (κ 0).real {n} := by
      have : (fun y : ℕ => if y = n then (1 : ℝ) else 0) = Set.indicator {n} (fun _ => (1 : ℝ)) := by
        funext y
        simp [Set.indicator]
      rw [this, integral_indicator (measurableSet_singleton n)]
      simp [measureReal_def]
    rw [h2] at h1
    have h3 : (κ 0).real {n} = 0 := h1.symm
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd h3 (measure_ne_top _ _)
  have huniv : κ 0 Set.univ = 0 := by
    have : (Set.univ : Set ℕ) = ⋃ n : ℕ, {n} := by
      ext k; simp
    rw [this]
    exact measure_iUnion_null hsingle
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

end OMA.MO150760

theorem OMA.solution : type_of% @OMA.S_mo_150760.main := by
  refine ⟨fun E _ κ _ => OMA.MO150760.partA E κ, ℕ, inferInstance, _, OMA.MO150760.partB_op,
    OMA.MO150760.partB_not⟩
