import Mathlib.Data.Nat.Prime.Basic

namespace OMA.S_mo_391490

/-!
MO 391490: Isogenous abelian schemes over a smooth variety over a finite field.

Question: Let S be a smooth variety over a finite field, and let X and Y be
isogenous abelian schemes over S. Must X and Y be either isomorphic or constant
as abelian schemes over S?

The answer is No: for a non-constant elliptic curve X/S we have End_S(X) = Z
with deg([n]) = n^2, and taking a finite cyclic subgroup G of prime order p
gives an isogeny phi : X -> Y = X/G of degree p (with dual isogeny phi_hat : Y -> X
satisfying phi_hat ∘ phi = [p] and phi ∘ phi_hat = [p]). If psi : Y -> X were an
isomorphism, then deg(psi) = 1 and deg(psi ∘ phi) = p would have to be a square
n^2, contradicting primality of p.

We formulate the positive claim as `main` (so its negation is proved as
`OMA.disproof`): in any isogeny system of abelian schemes over S with a
multiplicative degree function, if X and Y are isogenous via a prime-degree
isogeny with a dual isogeny, X is non-constant, and End(X) has square degrees,
must X and Y be isomorphic?

Credit: @yhay81
-/

/-- Abstract data of a category of abelian schemes over a base S equipped with
a multiplicative degree function on morphisms and a constancy predicate. -/
structure IsogenySystem where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  deg : ∀ {X Y : Obj}, Hom X Y → ℕ
  deg_id : ∀ X : Obj, deg (id X) = 1
  deg_comp : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    deg (comp g f) = deg g * deg f
  isConstant : Obj → Prop

/-- Two objects in an `IsogenySystem` are isomorphic if they admit mutually
inverse morphisms. -/
def IsIso (S : IsogenySystem) (X Y : S.Obj) : Prop :=
  ∃ (f : S.Hom X Y) (g : S.Hom Y X), S.comp g f = S.id X ∧ S.comp f g = S.id Y

/-- Positive claim of MO 391490 (to be disproved): if X and Y are isogenous
abelian schemes over S via a prime-degree isogeny (with dual isogeny), End(X)
consists of morphisms of square degree (as for a non-constant elliptic curve
with End(X) = Z), and neither X nor Y is constant, then X and Y are isomorphic. -/
theorem main :
    ∀ (S : IsogenySystem) (X Y : S.Obj) (p : ℕ),
      Nat.Prime p →
      ¬ S.isConstant X →
      ¬ S.isConstant Y →
      (∀ e : S.Hom X X, ∃ n : ℕ, S.deg e = n ^ 2) →
      (∃ (φ : S.Hom X Y) (φ_hat : S.Hom Y X),
        S.deg φ = p ∧ S.deg φ_hat = p ∧
        S.deg (S.comp φ_hat φ) = p ^ 2 ∧ S.deg (S.comp φ φ_hat) = p ^ 2) →
      IsIso S X Y := by
  sorry

end OMA.S_mo_391490
