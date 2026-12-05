import OMAStatements.S_mo_443947
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_443947.main := by
  intro I J _ _ f F
  refine ⟨⟨?_⟩, fun j => ⟨f.op.isPointwiseRightKanExtensionRanCounit F j⟩⟩
  let adj := f.op.ranAdjunction (Type _)
  let T : CostructuredArrow (OMA.S_mo_443947.fstar f) F :=
    CostructuredArrow.mk (adj.counit.app F)
  have hT : ∀ X : CostructuredArrow (OMA.S_mo_443947.fstar f) F,
      (OMA.S_mo_443947.fstar f).map (adj.homEquiv X.left F X.hom) ≫ T.hom = X.hom := by
    intro X
    change (OMA.S_mo_443947.fstar f).map (adj.homEquiv X.left F X.hom) ≫ adj.counit.app F = X.hom
    have h := adj.homEquiv_counit (X := X.left) (Y := F) (g := adj.homEquiv X.left F X.hom)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  exact
    { desc := fun s => s.ι.app T
      fac := fun s X => by
        let g : X ⟶ T := CostructuredArrow.homMk (adj.homEquiv X.left F X.hom) (hT X)
        exact s.w g
      uniq := fun s m hm => by
        have h := hm T
        have h1 : (OMA.S_mo_443947.ranCocone f F).ι.app T = 𝟙 _ := by
          change adj.homEquiv _ F (adj.counit.app F) = 𝟙 _
          rw [adj.homEquiv_unit, adj.right_triangle_components]
        rw [h1] at h
        exact (Category.id_comp m).symm.trans h }
