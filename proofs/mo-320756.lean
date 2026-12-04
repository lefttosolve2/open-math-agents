import OMAStatements.S_mo_320756
import Mathlib

-- C = Type with the exception monad T X = X + Bool.
-- Kleisli equalizer of f, g : Y -> X + Bool is the subtype where they agree (included by inl).
-- Non-equivalence: the one-point algebra is terminal in T.Algebra, so under an equivalence
-- some Kleisli object would receive exactly one map from the one-point type, but there are
-- always at least two (inr true and inr false).

open CategoryTheory CategoryTheory.Limits

namespace OMA

theorem tyext {X Y : Type} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

def excBind {X Y : Type} (f : X → Y ⊕ Bool) : X ⊕ Bool → Y ⊕ Bool
  | Sum.inl x => f x
  | Sum.inr b => Sum.inr b

def excFunctor : Type ⥤ Type where
  obj X := X ⊕ Bool
  map f := TypeCat.ofHom (Sum.map f id)
  map_id X := by
    apply tyext; intro x; cases x <;> rfl
  map_comp f g := by
    apply tyext; intro x; cases x <;> rfl

def excMonad : Monad Type where
  toFunctor := excFunctor
  η := { app := fun X => TypeCat.ofHom (Sum.inl : X → X ⊕ Bool)
         naturality := by
          intro X Y f; apply tyext; intro x; rfl }
  μ := { app := fun X => TypeCat.ofHom (excBind (id : X ⊕ Bool → X ⊕ Bool))
         naturality := by
          intro X Y f; apply tyext; intro x
          rcases x with (x | b) | b <;> rfl }
  assoc X := by
    apply tyext; intro x
    rcases x with ((x | b) | b) | b <;> rfl
  left_unit X := by
    apply tyext; intro x
    rcases x with x | b <;> rfl
  right_unit X := by
    apply tyext; intro x
    rcases x with x | b <;> rfl

theorem kcomp {X Y Z : Kleisli excMonad} (a : X ⟶ Y) (b : Y ⟶ Z) (x : X.of) :
    (a ≫ b).of x = excBind (fun y => b.of y) (a.of x) := by
  show excBind id (Sum.map (fun y => b.of y) id (a.of x)) = excBind (fun y => b.of y) (a.of x)
  generalize a.of x = s
  cases s <;> rfl

def liftFun {Z X : Type} (P : X → Prop) (h : Z → X ⊕ Bool)
    (hP : ∀ z x, h z = Sum.inl x → P x) : Z → {x // P x} ⊕ Bool := fun z =>
  match hz : h z with
  | Sum.inl x => Sum.inl ⟨x, hP z x hz⟩
  | Sum.inr b => Sum.inr b

theorem liftFun_spec {Z X : Type} (P : X → Prop) (h : Z → X ⊕ Bool)
    (hP : ∀ z x, h z = Sum.inl x → P x) (z : Z) :
    Sum.map Subtype.val id (liftFun P h hP z) = h z := by
  unfold liftFun
  split <;> simp [*]

theorem bind_incl {X : Type} (P : X → Prop) (s : {x // P x} ⊕ Bool) :
    excBind (fun e : {x // P x} => (Sum.inl e.1 : X ⊕ Bool)) s = Sum.map Subtype.val id s := by
  cases s <;> rfl

instance : HasEqualizers (Kleisli excMonad) := by
  apply (config := { allowSynthFailures := true }) hasEqualizers_of_hasLimit_parallelPair
  intro X Y f g
  let P : X.of → Prop := fun x => f.of x = g.of x
  let E : Kleisli excMonad := Kleisli.mk excMonad {x : X.of // P x}
  let ι : E ⟶ X := ⟨TypeCat.ofHom (fun e : {x : X.of // P x} => (Sum.inl e.1 : X.of ⊕ Bool))⟩
  have hι : ∀ e : {x : X.of // P x}, ι.of e = Sum.inl e.1 := fun e => rfl
  have w : ι ≫ f = ι ≫ g := by
    apply Kleisli.hom_ext
    apply tyext
    intro e
    rw [kcomp, kcomp, hι]
    exact e.2
  have hcond : ∀ (s : Fork f g) (z : s.pt.of) (x : X.of), s.ι.of z = Sum.inl x → P x := by
    intro s z x hz
    have h1 := congrArg (fun k : s.pt ⟶ Y => k.of z) s.condition
    simp only [kcomp, hz] at h1
    exact h1
  refine HasLimit.mk ⟨Fork.ofι ι w, Fork.IsLimit.mk _
    (fun s => ⟨TypeCat.ofHom (liftFun P (fun z => s.ι.of z) (hcond s))⟩) ?_ ?_⟩
  · intro s
    apply Kleisli.hom_ext
    apply tyext
    intro z
    rw [kcomp]
    show excBind (fun e : {x : X.of // P x} => (Sum.inl e.1 : X.of ⊕ Bool))
      (liftFun P (fun z => s.ι.of z) (hcond s) z) = s.ι.of z
    rw [bind_incl]
    exact liftFun_spec P (fun z => s.ι.of z) (hcond s) z
  · intro s m hm
    apply Kleisli.hom_ext
    apply tyext
    intro z
    have h1 := congrArg (fun k : s.pt ⟶ X => k.of z) hm
    have h2 : (m ≫ ι).of z = Sum.map Subtype.val id (m.of z) := by
      rw [kcomp]
      exact bind_incl P (m.of z)
    have h3 : Sum.map Subtype.val id (m.of z) = s.ι.of z := by
      rw [← h2]; exact h1
    have hinj : Function.Injective (Sum.map (Subtype.val : {x : X.of // P x} → X.of)
        (id : Bool → Bool)) :=
      Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
    apply hinj
    rw [h3]
    exact (liftFun_spec P (fun z => s.ι.of z) (hcond s) z).symm

def ptAlg : excMonad.Algebra where
  A := PUnit
  a := TypeCat.ofHom (fun _ => PUnit.unit)
  unit := by apply tyext; intro x; rfl
  assoc := by apply tyext; intro x; rfl

theorem notEquiv : IsEmpty (Kleisli excMonad ≌ excMonad.Algebra) := by
  refine ⟨fun e => ?_⟩
  let X : Kleisli excMonad := e.inverse.obj ptAlg
  let P1 : Kleisli excMonad := Kleisli.mk excMonad PUnit
  let f1 : P1 ⟶ X := ⟨TypeCat.ofHom (fun _ => (Sum.inr true : X.of ⊕ Bool))⟩
  let f2 : P1 ⟶ X := ⟨TypeCat.ofHom (fun _ => (Sum.inr false : X.of ⊕ Bool))⟩
  have h : f1 = f2 := by
    apply e.functor.map_injective
    rw [← cancel_mono (e.counitIso.hom.app ptAlg)]
    apply Monad.Algebra.Hom.ext
    apply tyext
    intro x
    exact Subsingleton.elim (α := PUnit) _ _
  have h2 := congrArg (fun k : P1 ⟶ X => k.of PUnit.unit) h
  have h3 : (Sum.inr true : X.of ⊕ Bool) = Sum.inr false := h2
  simp at h3

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_320756.main :=
  ⟨Type, inferInstance, OMA.excMonad, inferInstance, OMA.notEquiv⟩
