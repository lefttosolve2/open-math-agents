import OMAStatements.S_mo_360814
import Mathlib

-- Restriction of embeddings to the normal subfield L intertwines the Galois action.
theorem OMA.aux_mo_360814 (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [Normal ℚ L]
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    g.restrictNormal L * AlgHom.restrictNormal' (g.symm.toAlgHom.comp x) L =
      AlgHom.restrictNormal' x L := by
  refine AlgEquiv.ext fun y => (algebraMap L (AlgebraicClosure ℚ)).injective ?_
  rw [AlgEquiv.mul_apply, AlgEquiv.restrictNormal_commutes]
  simp [AlgHom.restrictNormal']

theorem OMA.solution : type_of% @OMA.S_mo_360814.main := by
  intro p _ L _ _ η r χ hχ
  refine ⟨fun x => ((η (AlgHom.restrictNormal' x L))⁻¹ : ℚ_[p]ˣ), ?_, ?_⟩
  · intro h
    have h1 := congrFun h L.val
    exact Units.ne_zero _ h1
  · intro g x
    have key : AlgHom.restrictNormal' (g.symm.toAlgHom.comp x) L =
        (g.restrictNormal L)⁻¹ * AlgHom.restrictNormal' x L :=
      eq_inv_mul_of_mul_eq (OMA.aux_mo_360814 L g x)
    show (↑(OMA.S_mo_360814.cyc p g ^ r) : ℚ_[p]) *
        ((η (AlgHom.restrictNormal' (g.symm.toAlgHom.comp x) L))⁻¹ : ℚ_[p]ˣ) =
      (↑(χ g) : ℚ_[p]) * ((η (AlgHom.restrictNormal' x L))⁻¹ : ℚ_[p]ˣ)
    rw [key, hχ g, map_mul, map_inv, ← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [mul_inv_rev, inv_inv]
    ac_rfl
