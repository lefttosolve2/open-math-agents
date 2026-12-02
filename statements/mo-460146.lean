import Mathlib
/-! # Universal property of Isbell duality
https://mathoverflow.net/questions/460146

Use the right adjoint on opposite corepresentables: its restriction is the
curried kernel. For Isbell this restriction is Yoneda. The comparison below
is a 2-cell of right adjoints, specified on the diagonal identities.
-/
namespace OMA.S_mo_460146
open CategoryTheory Opposite
universe u
abbrev P (C : Type u) [SmallCategory C] := Cᵒᵖ ⥤ Type u
abbrev Q (C : Type u) [SmallCategory C] := (C ⥤ Type u)ᵒᵖ
-- The left Isbell conjugate takes maps into representables.
def conjugate {C : Type u} [SmallCategory C] : P C ⥤ Q C where
  obj A := op (yoneda ⋙ coyoneda.obj (op A))
  map f := (Functor.whiskerLeft yoneda (coyoneda.map f.op)).op

theorem main : ∀ (C : Type u) [SmallCategory C] (L : P C ⥤ Q C) (R : Q C ⥤ P C) (adj : L ⊣ R)
    (e : ∀ X : C, ((L.obj (yoneda.obj X)).unop).obj X)
    (_ : ∀ {X Y : C} (f : X ⟶ Y), ((L.obj (yoneda.obj X)).unop).map f (e X) =
      ((L.map (yoneda.map f)).unop.app Y) (e Y)),
    ∃! p : (L ⟶ conjugate) × (𝟭 (P C) ⟶ conjugate ⋙ R),
      (∀ X : C, ((p.1.app (yoneda.obj X)).unop.app X) (𝟙 (yoneda.obj X)) = e X) ∧
      ∀ A, p.2.app A = adj.homEquiv A _ (p.1.app A) := by sorry
end OMA.S_mo_460146
