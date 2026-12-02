import OMAStatements.S_mo_430848

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_430848.main := by
  intro A B
  let c := CommRingCat.coproductCocone A B
  have h : IsLimit (BinaryFan.mk (Spec.map c.inl) (Spec.map c.inr)) :=
    mapIsLimitOfPreservesOfIsLimit Scheme.Spec c.inl.op c.inr.op
      (BinaryCofan.IsColimit.op (CommRingCat.coproductCoconeIsColimit A B))
  let e := h.conePointUniqueUpToIso (prodIsProd (Spec A) (Spec B))
  refine ⟨e, e ≪≫ prod.braiding (Spec A) (Spec B), ?_, ?_, rfl⟩
  · exact h.conePointUniqueUpToIso_hom_comp (prodIsProd (Spec A) (Spec B)) ⟨WalkingPair.left⟩
  · exact h.conePointUniqueUpToIso_hom_comp (prodIsProd (Spec A) (Spec B)) ⟨WalkingPair.right⟩
