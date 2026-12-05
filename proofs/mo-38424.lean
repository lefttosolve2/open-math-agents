import OMAStatements.S_mo_38424
import Mathlib
open CategoryTheory Limits OMA.S_mo_38424
private def L₁ : Type ⥤ E where
 obj X := (X, Empty)
 map f := (f, 𝟙 Empty)
 map_id _ := rfl
 map_comp _ _ := rfl
private def L₂ : Type ⥤ E where
 obj X := (Empty, X)
 map f := (𝟙 Empty, f)
 map_id _ := rfl
 map_comp _ _ := rfl
private def a₁ : L₁ ⊣ CategoryTheory.Prod.fst _ _ := Adjunction.mkOfHomEquiv {
 homEquiv := fun X Y => {
  toFun := fun f => f.1
  invFun := fun f => (f, TypeCat.ofHom Empty.elim)
  left_inv := by
    intro f
    apply Prod.ext
    · rfl
    · apply ConcreteCategory.hom_ext; intro x; cases x
  right_inv := fun _ => rfl }
 homEquiv_naturality_left_symm := fun _ _ => rfl
 homEquiv_naturality_right := fun _ _ => rfl }
private def a₂ : L₂ ⊣ CategoryTheory.Prod.snd _ _ := Adjunction.mkOfHomEquiv {
 homEquiv := fun X Y => {
  toFun := fun f => f.2
  invFun := fun f => (TypeCat.ofHom Empty.elim, f)
  left_inv := by
    intro f
    apply Prod.ext
    · apply ConcreteCategory.hom_ext; intro x; cases x
    · rfl
  right_inv := fun _ => rfl }
 homEquiv_naturality_left_symm := fun _ _ => rfl
 homEquiv_naturality_right := fun _ _ => rfl }
private theorem pw {A : Type} : Function.Bijective (fun s : Set A => (fun x => ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x) : Set A → Set A) := by
  have h (s : Set A) : (fun x => ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x) = s := by
    ext x
    constructor
    · rintro ⟨⟨⟨t,y⟩,hy⟩,rfl,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨(s,x),hx⟩,rfl,rfl⟩
  have hh : (fun s : Set A => (fun x => ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x)) = id := funext h
  rw [hh]
  exact Function.bijective_id
private theorem sums {A B : Type} : Function.Bijective (Sum.elim (@Sum.inl A B) Sum.inr) := by
  convert (Function.bijective_id : Function.Bijective (@id (Sum A B))) using 1
  funext x; cases x <;> rfl
private def P : Models := ⟨CategoryTheory.Prod.fst _ _, by
  letI : PreservesLimitsOfSize.{0,0} (CategoryTheory.Prod.fst Type Type) := a₁.rightAdjoint_preservesLimits
  infer_instance, fun _ => pw, fun _ _ => sums, ⟨()⟩, by change Subsingleton Unit; infer_instance⟩
private def Q : Models := ⟨CategoryTheory.Prod.snd _ _, by
  letI : PreservesLimitsOfSize.{0,0} (CategoryTheory.Prod.snd Type Type) := a₂.rightAdjoint_preservesLimits
  infer_instance, fun _ => pw, fun _ _ => sums, ⟨()⟩, by change Subsingleton Unit; infer_instance⟩
private abbrev A : E := (Empty, Unit)
private abbrev B : E := (Unit, Empty)
private def go : (Unit,Unit) ⟶ plus A B := (TypeCat.ofHom (fun _ => Sum.inr ()), TypeCat.ofHom (fun _ => Sum.inl ()))
private def back : plus A B ⟶ (Unit,Unit) := (TypeCat.ofHom (fun _ => ()),TypeCat.ofHom (fun _ => ()))
private theorem ret : back ≫ go = 𝟙 _ := by
  apply Prod.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> cases x with
  | inl a => cases a <;> rfl
  | inr b => cases b <;> rfl
theorem OMA.solution : type_of% @OMA.S_mo_38424.main := by
  constructor
  · intro h
    let M := P ⨯ Q
    let f : M ⟶ P := prod.fst
    let g : M ⟶ Q := prod.snd
    obtain ⟨u⟩ := M.property.2.2.2.1
    obtain ⟨x,_⟩ := (M.property.2.2.1 A B).2 (M.obj.map go u)
    cases x with
    | inl a => exact (f.hom.app A a).elim
    | inr b => exact (g.hom.app B b).elim
  · intro h
    let M := P ⨿ Q
    let f : P ⟶ M := coprod.inl
    let g : Q ⟶ M := coprod.inr
    let a := g.hom.app A ()
    let b := f.hom.app B ()
    haveI := M.property.2.2.2.2
    have inj : Function.Injective (M.obj.map back) := by
      intro x y e
      have z := congrArg (fun w => M.obj.map go w) e
      simp only [← types_comp_apply, ← CategoryTheory.Functor.map_comp, ret, CategoryTheory.Functor.map_id, types_id_apply] at z
      exact z
    have eq := inj (Subsingleton.elim (M.obj.map back (M.obj.map (inl A B) a)) (M.obj.map back (M.obj.map (inr A B) b)))
    have bad : Sum.inl a = Sum.inr b := (M.property.2.2.1 A B).1 eq
    cases bad
