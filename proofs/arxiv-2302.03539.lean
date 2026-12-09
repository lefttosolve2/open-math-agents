import OMAStatements.S_arxiv_2302_03539
import Mathlib

/-!
The graph map and the first projection are inverse measurable bijections intertwining the
actions, and pushing a measure with density `h ∘ φ` forward along `φ` gives the pushforward
with density `h`. Part 1 pushes a conformal measure forward along the graph map; part 2 takes
the image of a conformal graph measure under the first projection.
-/

open MeasureTheory OMA.S_arxiv_2302_03539 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03539.main := by
  intro X Y _ _ G H _ _ _ _ E _ _ ρ f hf heq hact ψ β hw
  have hgm : Measurable (graphMap f) := by
    unfold graphMap
    exact (measurable_id.prodMk hf).subtype_mk
  have hfm : Measurable (first (f := f)) := by
    unfold first
    exact measurable_fst.comp measurable_subtype_coe
  have hact_eq : ∀ g, graphAction ρ f heq g = graphMap f ∘ (fun x => g • x) ∘ first := by
    intro g
    funext p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((heq g p.val.1).trans (congrArg (ρ g • ·) p.property)).symm
  have hGA : ∀ g, Measurable (graphAction ρ f heq g) := by
    intro g
    rw [hact_eq g]
    exact hgm.comp ((hact g).comp hfm)
  have key1 : ∀ (m : Measure X) (h : Graph f → ENNReal), Measurable h →
      (m.withDensity (h ∘ graphMap f)).map (graphMap f) = (m.map (graphMap f)).withDensity h := by
    intro m h hh
    ext s hs
    rw [Measure.map_apply hgm hs, withDensity_apply _ (hgm hs), withDensity_apply _ hs,
      setLIntegral_map hs hh hgm]
    rfl
  have key2 : ∀ (m : Measure (Graph f)) (h : X → ENNReal), Measurable h →
      (m.withDensity (h ∘ first)).map first = (m.map first).withDensity h := by
    intro m h hh
    ext s hs
    rw [Measure.map_apply hfm hs, withDensity_apply _ (hfm hs), withDensity_apply _ hs,
      setLIntegral_map hs hh hfm]
    rfl
  refine ⟨fun μ hμ => ?_, fun ν hν => ?_⟩
  · obtain ⟨_, hd⟩ := hμ
    refine ⟨Measure.isProbabilityMeasure_map hgm.aemeasurable, fun g => ?_⟩
    rw [Measure.map_map (hGA g) hgm, hact_eq g]
    have hc : (graphMap f ∘ (fun x => g • x) ∘ first) ∘ graphMap f =
        graphMap f ∘ (fun x => g • x) := rfl
    rw [hc, ← Measure.map_map hgm (hact g), hd g]
    exact key1 μ (fun p => weight ψ β g (first p)) ((hw g).comp hfm)
  · obtain ⟨_, hd⟩ := hν
    have hid : (ν.map first).map (graphMap f) = ν := by
      rw [Measure.map_map hgm hfm]
      have hc : graphMap f ∘ first = id := funext fun p => Subtype.ext (Prod.ext rfl p.property)
      rw [hc, Measure.map_id]
    refine ⟨ν.map first, ⟨Measure.isProbabilityMeasure_map hfm.aemeasurable, fun g => ?_⟩, hid⟩
    rw [Measure.map_map (hact g) hfm]
    have hc : (fun x => g • x) ∘ first = first ∘ graphAction ρ f heq g := rfl
    rw [hc, ← Measure.map_map hfm (hGA g), hd g]
    exact key2 ν (weight ψ β g) (hw g)
