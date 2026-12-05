import Mathlib

/-!
# A second Brauer–Thrall statement for connected infinite Artin algebras

Source [MathOverflow 397869](https://mathoverflow.net/questions/397869), including the
follow-up suggestion to require the algebra to be connected.

An Artin algebra is modeled as a ring finite as a module over a commutative
Artinian base ring acting centrally. Connectedness means that all central
idempotents are zero or one. The representation-infinite hypothesis from the
usual second Brauer–Thrall statement is made explicit. Here it means there are
infinitely many isomorphism classes of finitely generated indecomposable left
modules, witnessed by a pairwise nonisomorphic sequence in `ModuleCat`.
The length in the conclusion is the composition length over the algebra.
-/

namespace OMA.S_mo_397869

open CategoryTheory

universe u

def InfinitelyManyIndecomposables (A : Type u) [Ring A]
    (property : ModuleCat.{u} A → Prop) : Prop :=
  ∃ M : ℕ → ModuleCat.{u} A,
    (∀ i, Module.Finite A (M i) ∧ Indecomposable (M i) ∧ property (M i)) ∧
      Pairwise (fun i j => IsEmpty (M i ≅ M j))

theorem main :
    ∀ {R A : Type u} [CommRing R] [IsArtinianRing R] [Ring A]
      [Algebra R A] [Module.Finite R A] [Infinite A],
      (∀ e : A, IsIdempotentElem e → (∀ a : A, Commute e a) → e = 0 ∨ e = 1) →
      InfinitelyManyIndecomposables A (fun _ => True) →
      Set.Infinite {n : ℕ | InfinitelyManyIndecomposables A
        (fun M => Module.length A M = (n : ℕ∞))} := by
  sorry

end OMA.S_mo_397869
