import Mathlib

/-!
# universally open and connected fibers

Source: https://mathoverflow.net/questions/291502 (MathOverflow, "universally open and connected fibers";
the question text is by its MathOverflow author, CC BY-SA). Listed on the desk as
https://lefttosolve.com/p/mo-291502

The question. Let `A` be a coherent ring and consider the map `Spec (A[[t]]) → Spec A` induced by the
inclusion `A → A[[t]]`. The source notes that this map is flat, asks whether it is universally open, and
whether it has connected fibers. It remarks that this is easy when `A` is noetherian.

Which part is stated. Both questions are open yes/no questions with no answer given in the source, so
`main` states their natural universal reading, for EVERY coherent ring `A`, as a conjunction:
1. the map is universally open (Mathlib's `UniversallyOpen`: every base change along a morphism of schemes
   `Y' → Spec A` is an open map);
2. for every point `y : Spec A`, the scheme-theoretic fiber of the map over `y` is connected
   (Mathlib's `ConnectedSpace`, which also requires nonemptiness; the fibers are nonempty because
   `A[[t]] → A`, `t ↦ 0`, is a retraction of the inclusion, so the map has a section).
A proof of `main` answers both questions yes. A counterexample to one conjunct refutes that conjunct.

Conventions.
- A coherent ring is a commutative ring in which every finitely generated ideal is finitely presented.
  This is the same definition used in `statements/mo-260823.lean`.
- `A[[t]]` is `PowerSeries A`; the map is `Spec` of the ring map `PowerSeries.C : A →+* A⟦X⟧`,
  i.e. `Spec (A[[t]]) ⟶ Spec A`.
- The fiber over `y` is the scheme-theoretic fiber `Scheme.Hom.fiber`, the pullback along `y`.
- Quantifiers: `A` ranges over all types `A : Type u` with a commutative ring structure.
-/

namespace OMA.S_mo_291502

open AlgebraicGeometry

universe u

/-- A coherent ring: every finitely generated ideal is finitely presented. -/
def CoherentRing (R : Type*) [CommRing R] : Prop :=
  ∀ I : Ideal R, I.FG → Module.FinitePresentation R I

/-- The morphism `Spec (A[[t]]) ⟶ Spec A` induced by the inclusion `A → A[[t]]`. -/
noncomputable def specPowerSeriesMap (A : Type u) [CommRing A] :
    Spec (CommRingCat.of (PowerSeries A)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.C : A →+* PowerSeries A))

/-- For every coherent ring `A`, the map `Spec (A[[t]]) → Spec A` is universally open, and every
fiber of it is connected. -/
theorem main :
    (∀ (A : Type u) [CommRing A], CoherentRing A → UniversallyOpen (specPowerSeriesMap A)) ∧
    (∀ (A : Type u) [CommRing A], CoherentRing A →
      ∀ y : Spec (CommRingCat.of A), ConnectedSpace ((specPowerSeriesMap A).fiber y)) := by
  sorry

end OMA.S_mo_291502
