import OMAStatements.S_mo_392206
import Mathlib

open Filter
open scoped Topology

namespace OMA.MO392206

open OMA.S_mo_392206

end OMA.MO392206

open Filter in
open scoped Topology in
open OMA.S_mo_392206 in
open OMA.MO392206 in
theorem OMA.solution : type_of% @OMA.S_mo_392206.main := by

  intro X I _ S _ hcover hdirected hS hcontinuous
  have hmap (i j : I) (hij : i ≤ j) (y : S i) :
      Filter.map (Subtype.val : S i → X) (𝓝 y) ≤
        Filter.map (Subtype.val : S j → X) (𝓝 (Set.inclusion (hS hij) y)) := by
    calc
      _ = Filter.map (Subtype.val : S j → X)
            (Filter.map (Set.inclusion (hS hij)) (𝓝 y)) := by
          rw [Filter.map_map]
          rfl
      _ ≤ _ := Filter.map_mono (hcontinuous i j hij).continuousAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcover x
    refine ⟨i, ⟨x, hi⟩, rfl, ?_⟩
    rw [← Filter.map_pure (Subtype.val : S i → X) (⟨x, hi⟩ : S i)]
    exact Filter.map_mono (pure_le_nhds _)
  · intro f g x hfg ⟨i, y, hy, hg⟩
    exact ⟨i, y, hy, hfg.trans hg⟩
  · intro f g x ⟨i, y, hy, hf⟩ ⟨j, z, hz, hg⟩
    obtain ⟨k, hik, hjk⟩ := hdirected i j
    have hz' : Set.inclusion (hS hjk) z = Set.inclusion (hS hik) y :=
      Subtype.ext (hz.trans hy.symm)
    refine ⟨k, Set.inclusion (hS hik) y, hy, sup_le (hf.trans (hmap i k hik y)) ?_⟩
    exact hg.trans (hz' ▸ hmap j k hjk z)
  · intro f x
    constructor
    · intro ⟨i, y, hy, hf⟩
      refine ⟨i, y, hy, hf (by simp [Filter.mem_map]), ?_⟩
      have hleft : liftToStage y ∘ (Subtype.val : S i → X) = id := by
        funext t
        simp [liftToStage, t.property]
      calc
        Filter.map (liftToStage y) f ≤
            Filter.map (liftToStage y) (Filter.map (Subtype.val : S i → X) (𝓝 y)) :=
          Filter.map_mono hf
        _ = 𝓝 y := by rw [Filter.map_map, hleft, Filter.map_id]
    · intro ⟨i, y, hy, hmem, hconverges⟩
      refine ⟨i, y, hy, ?_⟩
      have hright : (Subtype.val : S i → X) ∘ liftToStage y =ᶠ[f] id :=
        hmem.mono (fun t ht => by simp [liftToStage, ht])
      have ht := Filter.map_mono (m := (Subtype.val : S i → X)) hconverges
      rw [Filter.map_map, Filter.map_congr hright, Filter.map_id] at ht
      exact ht

