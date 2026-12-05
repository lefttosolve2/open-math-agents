import OMAStatements.S_mo_90655

/-!
# Proof for MO 90655

Uses Mathlib's adjunctions (`Rep.indResAdjunction`, `Rep.resIndAdjunction`) and
finite-index isomorphism (`Rep.indCoindNatIso`, `Rep.indCoindIso`), plus
finite-dimensionality of `coind S.subtype A` inside `H → A.V`.
-/

open CategoryTheory Rep

theorem OMA.solution : type_of% @OMA.S_mo_90655.main := by
  intro k H _ _ _ S
  classical
  have : S.FiniteIndex := inferInstance
  refine ⟨⟨Rep.indResAdjunction k S.subtype⟩, ⟨Rep.resIndAdjunction k S⟩,
    ⟨Rep.indCoindNatIso k S⟩, fun A hA => ?_⟩
  have hcoind : FiniteDimensional k (coind S.subtype A).V := by
    change Module.Finite k (Representation.coindV S.subtype A.ρ)
    infer_instance
  refine ⟨Module.Finite.of_surjective (Rep.indCoindIso A).inv.hom.toLinearMap fun x =>
    ⟨(Rep.indCoindIso A).hom.hom x, ?_⟩, hcoind⟩
  change ((Rep.indCoindIso A).hom ≫ (Rep.indCoindIso A).inv).hom x = x
  rw [(Rep.indCoindIso A).hom_inv_id]
  rfl
