import OMAStatements.S_mo_191677

open OMA.S_mo_191677
open CategoryTheory Opposite

namespace OMA.P_mo_191677

def ret : (Typeᵒᵖ ⥤ Type) ⥤ Type where
  obj F := F.obj (op Unit) × F.obj (op Empty)
  map a := ↾fun p => (a.app (op Unit) p.1, a.app (op Empty) p.2)
  map_id F := by
    apply TypeCat.homEquiv.injective
    funext p
    rfl
  map_comp a b := by
    apply TypeCat.homEquiv.injective
    funext p
    rfl

def component (X : Type) : (ret.obj (yoneda.obj X)) ≃ X where
  toFun p := TypeCat.homEquiv (show Unit ⟶ X from p.1) ()
  invFun x := (↾fun _ => x, ↾fun e => Empty.elim e)
  left_inv p := by
    apply Prod.ext
    · apply TypeCat.homEquiv.injective
      funext u
      cases u
      rfl
    · apply TypeCat.homEquiv.injective
      funext e
      exact Empty.elim e
  right_inv x := rfl

def retractIso : (yoneda : Type ⥤ Typeᵒᵖ ⥤ Type) ⋙ ret ≅ 𝟭 Type :=
  NatIso.ofComponents (fun X => (component X).toIso) (by
    intro X Y f
    apply TypeCat.homEquiv.injective
    funext p
    rfl)

abbrev K : Typeᵒᵖ ⥤ Type := (Functor.const Typeᵒᵖ).obj Bool

def evaluate (a : K ⟶ yoneda.obj Bool) : Bool → Bool :=
  fun b => TypeCat.homEquiv (show Unit ⟶ Bool from a.app (op Unit) b) ()

lemma evaluate_injective : Function.Injective evaluate := by
  intro a b h
  have hunit : a.app (op Unit) = b.app (op Unit) := by
    apply TypeCat.homEquiv.injective
    funext x
    apply TypeCat.homEquiv.injective
    funext u
    cases u
    exact congrFun h x
  apply NatTrans.ext
  funext X
  let f : op Unit ⟶ X := (TypeCat.ofHom (fun _ : X.unop => ())).op
  have ha := a.naturality f
  have hb := b.naturality f
  change 𝟙 Bool ≫ a.app X = a.app (op Unit) ≫ (yoneda.obj Bool).map f at ha
  change 𝟙 Bool ≫ b.app X = b.app (op Unit) ≫ (yoneda.obj Bool).map f at hb
  rw [Category.id_comp] at ha hb
  rw [ha, hb, hunit]

end OMA.P_mo_191677

open OMA.P_mo_191677

theorem OMA.solution : type_of% @OMA.S_mo_191677.main := by
  refine ⟨ret, ⟨retractIso⟩, ?_⟩
  rintro ⟨a⟩
  let e := a.homEquiv K Bool
  let f : (Bool × Bool → Bool) → (Bool → Bool) :=
    fun g => evaluate (e (TypeCat.ofHom g))
  have hf : Function.Injective f := by
    intro x y h
    apply TypeCat.homEquiv.symm.injective
    exact e.injective (evaluate_injective h)
  have hc := Fintype.card_le_of_injective f hf
  simp [Fintype.card_fun, Fintype.card_prod] at hc
