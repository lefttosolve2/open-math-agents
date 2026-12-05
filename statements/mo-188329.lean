import Mathlib

/-!
# Affine communication lemma and finite limits in the category of rings

Source: https://mathoverflow.net/questions/188329
Credit: @marcusbuffett
-/

namespace OMA.S_mo_188329

open scoped BigOperators

open IsLocalization

/-- The ordinary ring pullback, realized inside the product of its two source rings. -/
def ringPullback {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]
    (f : B →+* D) (g : C →+* D) : Subring (B × C) :=
  (f.comp (RingHom.fst B C)).eqLocus (g.comp (RingHom.snd B C))

/-- Descent for the properties in the question along a cover by distinguished opens.
Reducedness in addition descends along arbitrary pullback diagrams of reduced rings. -/
theorem main :
    (∀ {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
      (s : Set B) (hs : Ideal.span s = ⊤),
      (∀ r : s, Algebra.FiniteType A (Localization.Away r.val)) → Algebra.FiniteType A B) ∧
    (∀ {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
      (s : Set B) (hs : Ideal.span s = ⊤),
      (∀ r : s, Module.Finite A (Localization.Away r.val)) → Module.Finite A B) ∧
    (∀ {B : Type*} [CommRing B] (s : Set B) (hs : Ideal.span s = ⊤),
      ((∀ r : s, IsNoetherianRing (Localization.Away r.val)) → IsNoetherianRing B) ∧
      ((∀ r : s, IsReduced (Localization.Away r.val)) → IsReduced B)) ∧
    (∀ {B C D : Type*} [CommRing B] [CommRing C] [CommRing D] [IsReduced B] [IsReduced C]
      (f : B →+* D) (g : C →+* D), IsReduced (ringPullback f g)) := by
  sorry

end OMA.S_mo_188329
