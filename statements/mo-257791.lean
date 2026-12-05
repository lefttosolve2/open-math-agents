import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# A counterexample to the formal local criterion of finiteness

Source: https://mathoverflow.net/questions/257791
Counterexample: https://mathoverflow.net/questions/257791#comment635733_257791

The first specific question already has a negative answer among schemes.
The counterexample has a finite and unramified diagonal. At every source
point the map on local rings induces an isomorphism of the maximal-ideal
adic completions, so in particular that map is finite. The last condition
is expressed by requiring the isomorphism to agree with the stalk map on
the images of the original local rings. This formalizes the negative answer
before the source's separate follow-up about additional global hypotheses.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace OMA.S_mo_257791

theorem main : ∃ (X Y : Scheme.{0}) (f : X ⟶ Y),
    IsFinite (pullback.diagonal f) ∧ FormallyUnramified (pullback.diagonal f) ∧
    (∀ x : X,
      let A := (Y.presheaf.stalk (f x)).carrier
      let B := (X.presheaf.stalk x).carrier
      ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
        ∀ a : A, e (algebraMap A _ a) = algebraMap B _ ((f.stalkMap x).hom a)) ∧
    ¬ IsFinite f := by
  sorry

end OMA.S_mo_257791
