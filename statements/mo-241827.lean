import Mathlib

/- Source: https://mathoverflow.net/questions/241827

All elements of the full ambient hierarchy are tagged by their simple type.
At an arrow type, functionality is injectivity of restriction and fullness
is surjectivity onto all set-theoretic functions on the submodel types.
-/
namespace OMA.S_mo_241827

inductive Ty
  | base
  | arr (dom cod : Ty)

abbrev Den (A : Type) : Ty → Type
  | .base => A
  | .arr a b => Den A a → Den A b

structure Submodel (A : Type) where
  carrier (a : Ty) : Set (Den A a)
  app {a b : Ty} {f : Den A (.arr a b)} {x : Den A a} :
    f ∈ carrier (.arr a b) → x ∈ carrier a → f x ∈ carrier b
  k (a b : Ty) : (fun x _ => x) ∈ carrier (.arr a (.arr b a))
  s (a b c : Ty) : (fun f g x => f x (g x)) ∈
    carrier (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))

def Submodel.restrict {A : Type} (M : Submodel A) (a b : Ty)
    (f : M.carrier (.arr a b)) (x : M.carrier a) : M.carrier b :=
  ⟨f.val x.val, M.app f.property x.property⟩

theorem main : ∀ (A : Type) [Infinite A] (X : Set A),
    X.Infinite → Xᶜ.Infinite → ∃ M : Submodel A,
    Disjoint (M.carrier .base) X ∧
    (∀ a b, Function.Injective (M.restrict a b)) ∧
    (∀ a b, Function.Surjective (M.restrict a b)) := by
  sorry

end OMA.S_mo_241827
