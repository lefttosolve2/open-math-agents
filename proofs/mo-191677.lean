import OMAStatements.S_mo_191677
import Mathlib

namespace OMA.P_mo_191677

open CategoryTheory Opposite

/-- The functor sending a presheaf P on sets to P(1) × P(0). -/
def s : (Typeᵒᵖ ⥤ Type) ⥤ Type where
  obj P := P.obj (op PUnit) × P.obj (op PEmpty)
  map α := TypeCat.ofHom (fun x => (α.app (op PUnit) x.1, α.app (op PEmpty) x.2))
  map_id P := by
    ext x <;> rfl
  map_comp α β := by
    ext x <;> rfl

/-- The bijection (1 → X) × (0 → X) ≃ X. -/
def eqv (X : Type) : ((PUnit ⟶ X) × (PEmpty ⟶ X)) ≃ X where
  toFun x := x.1 PUnit.unit
  invFun x := (TypeCat.ofHom (fun _ => x), TypeCat.ofHom (fun e => e.elim))
  left_inv := by
    rintro ⟨f, g⟩
    refine Prod.ext ?_ ?_
    · ext u
      rfl
    · ext e
      exact e.elim
  right_inv := fun x => rfl

/-- The retraction isomorphism. -/
def phi : yoneda ⋙ s ≅ 𝟭 Type :=
  NatIso.ofComponents (fun X => (eqv X).toIso) (by
    intro X Y f
    ext x
    rfl)

/-- The constant presheaf at Bool. -/
abbrev P : Typeᵒᵖ ⥤ Type := (Functor.const Typeᵒᵖ).obj Bool

/-- Evaluation of a natural transformation at the point. -/
def ev (η : P ⟶ yoneda.obj Bool) : Bool → Bool :=
  fun b => (show PUnit ⟶ Bool from (η.app (op PUnit)) b) PUnit.unit

lemma ev_key (η : P ⟶ yoneda.obj Bool) (X : Typeᵒᵖ) (b : Bool) (x : X.unop) :
    (show X.unop ⟶ Bool from (η.app X) b) x = ev η b := by
  have h := η.naturality (X := X) (Y := op PUnit)
    (Quiver.Hom.op (TypeCat.ofHom (fun _ : PUnit => x)))
  have h2 := congrArg (fun m => (show PUnit ⟶ Bool from m b) PUnit.unit) h
  exact h2.symm

lemma ev_inj : Function.Injective ev := by
  intro η η' h
  apply NatTrans.ext
  funext X
  ext b
  change (show X.unop ⟶ Bool from (η.app X) b) = (show X.unop ⟶ Bool from (η'.app X) b)
  ext x
  have h1 := ev_key η X b x
  have h2 := ev_key η' X b x
  exact h1.trans ((congrFun h b).trans h2.symm)

end OMA.P_mo_191677

open CategoryTheory Opposite OMA.P_mo_191677

theorem OMA.solution : type_of% @OMA.S_mo_191677.main := by
  refine ⟨Type, inferInstance, s, phi, ?_⟩
  rintro ⟨adj, -⟩
  let e := adj.homEquiv P Bool
  let F : (Bool × Bool → Bool) → (Bool → Bool) := fun h => ev (e (TypeCat.ofHom h))
  have hF : Function.Injective F := by
    intro h h' hh
    have h1 := e.injective (ev_inj hh)
    funext x
    exact congrArg (fun m : (Bool × Bool) ⟶ Bool => m x) h1
  have hc := Fintype.card_le_of_injective F hF
  simp at hc
