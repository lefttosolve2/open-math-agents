import OMAStatements.S_mo_419873

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  constructor
  · intro C D _ _ _ _ F G _ _ e α
    let W : (D ⥤ FintypeCat) ≌ (C ⥤ FintypeCat) := e.congrLeft.symm
    let m : Aut G ≃* Aut F :=
      (W.fullyFaithfulFunctor.autMulEquivOfFullyFaithful G).trans (Aut.autMulEquivOfIso α)
    -- On each fibre, the map evaluates at the corresponding object and conjugates by α.
    have hc : Continuous m := by
      rw [Topology.IsInducing.continuous_iff (autEmbedding_isClosedEmbedding F).isInducing,
        continuous_pi_iff]
      intro X
      change Continuous ((Aut.autMulEquivOfIso (α.app X)) ∘
        (fun σ : Aut G ↦ autEmbedding G σ (e.functor.obj X)))
      exact continuous_of_discreteTopology.comp
        ((continuous_apply (e.functor.obj X)).comp continuous_induced_dom)
    exact ⟨{ m with
      continuous_toFun := hc
      continuous_invFun := hc.continuous_symm_of_equiv_compact_to_t2 }⟩
  · exact ProfiniteGrp.isIso_toLimit _
