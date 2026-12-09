import Mathlib

/-!
# Triangulated category with finitely many indecomposables and all objects have period 4

Source: https://mathoverflow.net/questions/249033
Credit: @SirMacke

The source fixes the conventions: a triangulated category is `k`-linear over a field `k`, locally
finite (all Hom spaces finite-dimensional over `k`) and Krull-Schmidt. It asks three questions about
such categories with finitely many indecomposables in which all objects have period (at most) 4:

1. Is there a list of them? (a classification request: not a proposition)
2. Is there one not equivalent to the stable category of a self-injective representation-finite
   algebra? (needs stable module categories as triangulated categories, absent from Mathlib)
3. Is there one with `S⁴` not isomorphic to the identity, `S` the suspension functor?

`main` states question 3, the definite yes/no question, as the existence statement it asks about.

Conventions used:
* `k`-linear triangulated: `C` is a triangulated category (`Pretriangulated` + octahedron axiom
  `IsTriangulated`) with a `k`-linear structure for which every shift functor is `k`-linear.
* Krull-Schmidt (standard definition): every object is a finite direct sum of objects with local
  endomorphism rings.
* Finitely many indecomposables: up to isomorphism, i.e. a finite list of objects such that every
  indecomposable object is isomorphic to one of them.
* "All objects have period 4": `X⟦4⟧ ≅ X` for every object `X`. This is the reading the question needs
  (compare the source's penny-farthing remark: `Ω³(M) ≅ M` for all `M`, yet `Ω³ ≇ id`); reading
  "period at most 4" as allowing some object of period 3 would make question 3 trivial, since then
  `X⟦4⟧ = X⟦1⟧ ≇ X`.
* "`S⁴` is not isomorphic to the identity": there is no natural isomorphism `shiftFunctor C 4 ≅ 𝟭 C`.
* `C` is taken small (`Type`, morphisms in `Type`); a category with finitely many indecomposables
  and finite-dimensional Hom spaces is equivalent to a small one, so this loses nothing.
-/

namespace OMA.S_mo_249033

open CategoryTheory Limits Pretriangulated

theorem main :
    ∃ (k : Type) (_ : Field k) (C : Type) (_ : Category.{0} C) (_ : Preadditive C)
      (_ : HasZeroObject C) (_ : HasShift C ℤ) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive)
      (_ : Pretriangulated C) (_ : IsTriangulated C) (_ : Linear k C)
      (_ : ∀ n : ℤ, (shiftFunctor C n).Linear k),
      -- locally finite: Hom spaces are finite-dimensional over `k`
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧
      -- Krull-Schmidt: every object is a finite biproduct of objects with local endomorphism rings
      (∀ X : C, ∃ (n : ℕ) (Y : Fin n → C) (_ : HasBiproduct Y),
        (∀ i, IsLocalRing (End (Y i))) ∧ Nonempty (X ≅ ⨁ Y)) ∧
      -- finitely many indecomposable objects up to isomorphism
      (∃ (m : ℕ) (L : Fin m → C), ∀ X : C, Indecomposable X → ∃ i, Nonempty (X ≅ L i)) ∧
      -- every object has period 4 under the suspension
      (∀ X : C, Nonempty ((shiftFunctor C (4 : ℤ)).obj X ≅ X)) ∧
      -- but `S⁴` is not isomorphic to the identity functor
      IsEmpty (shiftFunctor C (4 : ℤ) ≅ 𝟭 C) := by
  sorry

end OMA.S_mo_249033
