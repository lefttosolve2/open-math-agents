import OMAStatements.S_mo_364779
open OMA.S_mo_364779
namespace OMAAux_S_mo_364779

theorem main_aux :
    ∀ (S : Type) (F : Set (ℝ → S)),
      (∃ T : TopologicalSpace S, ∀ f : ℝ → S,
        f ∈ F ↔ @Continuous ℝ S inferInstance T f) ↔
      ∀ f : ℝ → S, (∀ U : Set S, (∀ g ∈ F, IsOpen (g ⁻¹' U)) →
        IsOpen (f ⁻¹' U)) → f ∈ F  := by
  intro S F
  let T' : TopologicalSpace S :=
    { IsOpen := fun U => ∀ g ∈ F, IsOpen (g ⁻¹' U)
      isOpen_univ := fun g _ => by simp
      isOpen_inter := fun U V hU hV g hg => by
        rw [Set.preimage_inter]; exact (hU g hg).inter (hV g hg)
      isOpen_sUnion := fun s hs g hg => by
        rw [Set.preimage_sUnion]; exact isOpen_biUnion fun U hU => hs U hU g hg }
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT]
    letI := T
    refine continuous_def.mpr fun U hU => hf U fun g hg => ?_
    exact ((hT g).mp hg).isOpen_preimage U hU
  · intro h
    refine ⟨T', fun f => ⟨fun hf => ?_, fun hf => h f fun U hU => ?_⟩⟩
    · letI := T'
      exact continuous_def.mpr fun U hU => hU f hf
    · letI := T'
      exact hf.isOpen_preimage U hU
end OMAAux_S_mo_364779

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by exact @OMAAux_S_mo_364779.main_aux
