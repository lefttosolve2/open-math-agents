import OMAStatements.S_mo_157728
import Mathlib

/-!
In the join, the unique arrow `m` from the left empty type to the right one-point type is a
monomorphism (nothing on the right maps to the left, and two maps into the empty type agree).
A classifier would make `m` a pullback of the truth arrow along `χ m`. The left one-point type
has a cone over that cospan (two arrows from a left object to any object receiving an arrow from
a right object are equal), so the pullback property gives an arrow from the left one-point type
to the left empty type, i.e. a function from a point to the empty type.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_157728.main := by
  rintro ⟨⟨c⟩⟩
  let m : (Join.left (PEmpty : Type) : Join Type Type) ⟶ Join.right (PUnit : Type) :=
    Join.edge _ _
  have hm : Mono m := by
    refine ⟨fun {Z} g h _ => ?_⟩
    cases Z with
    | left z =>
      have aux : ∀ a b : ULift.{0, 0} (z ⟶ (PEmpty : Type)), a = b := fun a b =>
        ULift.ext a b (TypeCat.homEquiv.injective
          (funext fun x => (TypeCat.homEquiv a.down x).elim))
      exact aux g h
    | right z => exact (Join.false_of_right_to_left g).elim
  have key : ∀ (X : Join Type Type) (_ : Join.right (PUnit : Type) ⟶ X)
      (a b : (Join.left (PUnit : Type) : Join Type Type) ⟶ X), a = b := by
    intro X f a b
    cases X with
    | left x => exact (Join.false_of_right_to_left f).elim
    | right x => exact Subsingleton.elim a b
  have hpb := c.isPullback m
  have w : Join.edge (PUnit : Type) (PUnit : Type) ≫ c.χ m =
      c.χ₀ (Join.left (PUnit : Type)) ≫ c.truth := key _ (c.χ m) _ _
  have l : ULift.{0, 0} ((PUnit : Type) ⟶ (PEmpty : Type)) := hpb.lift _ _ w
  exact (TypeCat.homEquiv l.down PUnit.unit).elim
