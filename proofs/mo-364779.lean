import OMAStatements.S_mo_364779
import Mathlib

-- Credit: @Oceanswave

/-!
# Realizing a family of real paths as the continuous functions for a topology

A set `F : Set (ℝ → S)` is realized as the family of all continuous maps `ℝ → S`
for some topology `T` on `S` if and only if `F` is closed under the final
(coinduced) topology test: every `f : ℝ → S` for which `f ⁻¹' U` is open
whenever `g ⁻¹' U` is open for all `g ∈ F` belongs to `F`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT]
    refine ⟨fun U hU => hf U fun g hg => ?_⟩
    exact ((hT g).mp hg).isOpen_preimage U hU
  · intro hF
    let T : TopologicalSpace S :=
      { IsOpen := fun U => ∀ g ∈ F, IsOpen (g ⁻¹' U)
        isOpen_univ := fun _ _ => by rw [Set.preimage_univ]; exact isOpen_univ
        isOpen_inter := fun _ _ hU hV g hg => by
          rw [Set.preimage_inter]
          exact (hU g hg).inter (hV g hg)
        isOpen_sUnion := fun _ hs g hg => by
          rw [Set.preimage_sUnion]
          exact isOpen_biUnion fun U hU => hs U hU g hg }
    refine ⟨T, fun f => ⟨fun hf => ⟨fun _ hU => hU f hf⟩, fun hf => ?_⟩⟩
    exact hF f fun U hU => hf.isOpen_preimage U hU
