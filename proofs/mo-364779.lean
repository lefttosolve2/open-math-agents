import OMAStatements.S_mo_364779

namespace OMA.P_mo_364779

theorem solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT f]
    exact @continuous_def ℝ S inferInstance T f |>.mpr fun U hU =>
      hf U fun g hg => (@continuous_def ℝ S inferInstance T g |>.mp ((hT g).mp hg)) U hU
  · intro hF
    let T : TopologicalSpace S :=
      { IsOpen := fun U => ∀ g ∈ F, IsOpen (g ⁻¹' U)
        isOpen_univ := fun _ _ => isOpen_univ
        isOpen_inter := fun U V hU hV g hg => (hU g hg).inter (hV g hg)
        isOpen_sUnion := fun s hs g hg => by
          rw [Set.preimage_sUnion]
          exact isOpen_biUnion fun U hU => hs U hU g hg }
    refine ⟨T, fun f => ?_⟩
    constructor
    · intro hf
      exact (@continuous_def ℝ S inferInstance T f).mpr fun U hU => hU f hf
    · intro hcont
      exact hF f fun U hU => (@continuous_def ℝ S inferInstance T f).mp hcont U hU

end OMA.P_mo_364779

theorem OMA.solution : type_of% @OMA.S_mo_364779.main :=
  OMA.P_mo_364779.solution
