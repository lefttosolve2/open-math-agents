import OMAStatements.S_arxiv_2302_03539
import Mathlib

open scoped ENNReal
open MeasureTheory
open OMA.S_arxiv_2302_03539

theorem map_withDensity_comp' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {φ : α → β} (hφ : Measurable φ) {h : β → ℝ≥0∞} (hh : Measurable h) :
    (ν.withDensity (fun a => h (φ a))).map φ = (ν.map φ).withDensity h := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hh hφ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03539.main := by
  intro X Y _ _ G H _ _ _ _ E _ _ ρ f hf heq hact ψ β hw
  have mgm : Measurable (graphMap f) := (measurable_id.prodMk hf).subtype_mk
  have mfirst : Measurable (fun p : Graph f => first p) :=
    measurable_fst.comp measurable_subtype_coe
  have hgf : ∀ p : Graph f, graphMap f (first p) = p := by
    rintro ⟨⟨x, y⟩, hxy⟩
    apply Subtype.ext
    simp only [graphMap, first]
    exact Prod.ext rfl hxy
  have hact' : ∀ g : G, graphAction ρ f heq g = fun p => graphMap f (g • first p) := by
    intro g
    funext p
    apply Subtype.ext
    obtain ⟨⟨x, y⟩, hxy⟩ := p
    simp only [graphAction, graphMap, first]
    refine Prod.ext rfl ?_
    simp only
    rw [heq g x, hxy]
  have mga : ∀ g : G, Measurable (graphAction ρ f heq g) := by
    intro g
    rw [hact' g]
    exact mgm.comp ((hact g).comp mfirst)
  have hmapid : ∀ ν : Measure (Graph f), (ν.map first).map (graphMap f) = ν := by
    intro ν
    rw [Measure.map_map mgm mfirst]
    have : (graphMap f ∘ fun p : Graph f => first p) = id := funext hgf
    rw [this, Measure.map_id]
  refine ⟨?_, ?_⟩
  · intro μ ⟨hprob, hconf⟩
    refine ⟨Measure.isProbabilityMeasure_map mgm.aemeasurable, fun g => ?_⟩
    rw [Measure.map_map (mga g) mgm]
    have : (graphAction ρ f heq g ∘ graphMap f) = graphMap f ∘ (fun x : X => g • x) := by
      funext x
      rw [hact' g]
      rfl
    rw [this, ← Measure.map_map mgm (hact g), hconf g]
    have h := map_withDensity_comp' μ mgm ((hw g).comp mfirst)
    have hfun : (fun a : X => weight ψ β g (first (graphMap f a))) = weight ψ β g := rfl
    simp only [Function.comp_def] at h
    rw [hfun] at h
    show _ = (Measure.map (graphMap f) μ).withDensity (fun p => weight ψ β g (first p))
    exact h
  · intro ν ⟨hprob, hconf⟩
    refine ⟨ν.map first, ⟨Measure.isProbabilityMeasure_map mfirst.aemeasurable, fun g => ?_⟩, hmapid ν⟩
    rw [Measure.map_map (hact g) mfirst]
    have : ((fun x : X => g • x) ∘ fun p : Graph f => first p) =
        (fun p : Graph f => first p) ∘ graphAction ρ f heq g := by
      funext p
      rfl
    rw [this, ← Measure.map_map mfirst (mga g), hconf g,
      map_withDensity_comp' ν mfirst (hw g)]
