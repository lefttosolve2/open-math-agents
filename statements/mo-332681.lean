import Mathlib

/-!
# Locally noetherian (AB4*) Grothendieck categories have enough small projectives?

Source: https://mathoverflow.net/questions/332681 (question by Aurélien Djament, 2019; CC BY-SA),
listed on the desk as https://lefttosolve.com/p/mo-332681

The question, in the words of the source: let `A` be a Grothendieck category satisfying (AB4*)
(exact products). Assuming that, moreover, `A` is locally noetherian, must `A` have enough small
projective objects (so that it is equivalent to a category of additive functors from a small
preadditive category to abelian groups)? If so, may "locally noetherian" be relaxed to "locally
finitely presented", or even "locally finitely generated" of (AB6)?

Which part is stated. `main` states the first question, in its universal reading: for EVERY
Grothendieck category `C` with exact products that is locally noetherian, `C` has enough small
projective objects. A proof answers "yes"; a counterexample (a locally noetherian AB4* Grothendieck
category without enough small projectives) answers "no". The two follow-up questions ("may
`locally noetherian` be relaxed to locally finitely presented, or to locally finitely generated
(AB6)?") are conditional on a yes answer and are not stated here.

Conventions (each notion is written out in Lean below, with Mathlib's definitions where they exist).
- Grothendieck category: `IsGrothendieckAbelian.{v} C` (Mathlib): abelian, AB5 (exact filtered
  colimits), and a separator, with hom-sets in the universe `v`. Mathlib's definition is the one
  invariant under equivalence, and it is the standard one.
- AB4*: Mathlib's `AB4Star C`: `C` has products (automatic for a Grothendieck category) and, for
  every `ι : Type v`, products indexed by `ι` are exact (`HasExactLimitsOfShape (Discrete ι) C`);
  equivalently the product of a family of short exact sequences is short exact.
- Locally noetherian: there is a family `G` of noetherian objects (Mathlib `IsNoetherianObject`:
  every increasing sequence of subobjects stabilises) which is separating (Mathlib `IsSeparating`).
  This is the usual definition (equivalently, every object is the union of its noetherian
  subobjects). `G` is an `ObjectProperty`, i.e. a class of objects; in a Grothendieck category the
  noetherian objects form an essentially small class, so this is the same as asking for a set.
- Small object (in the sense of Mitchell/Freyd, as in the source): `P` is small when `Hom(P, -)`
  commutes with direct sums, i.e. the abelian-group-valued functor `Hom(P, -)`
  (`preadditiveCoyoneda.obj (op P) : C ⥤ AddCommGrpCat`) preserves coproducts indexed by any
  `ι : Type v`. (The `Type`-valued `coyoneda` would be wrong here: coproducts in `Type` are
  disjoint unions, so no object would be small.)
- Enough small projectives: there is a separating family `G` of projective small objects;
  equivalently every object is a quotient of a coproduct of small projectives, equivalently
  (Freyd–Mitchell/Gabriel) `C` is equivalent to the category of additive functors from a small
  preadditive category to abelian groups. Small projectives in a Grothendieck category are
  finitely generated, so they form an essentially small class and a class is the same as a set.
-/

namespace OMA.S_mo_332681

open CategoryTheory Limits

universe u v

/-- `C` is locally noetherian: it has a separating family (an `ObjectProperty`) of noetherian
objects. -/
def IsLocallyNoetherian (C : Type u) [Category.{v} C] : Prop :=
  ∃ G : ObjectProperty C, (∀ N, G N → IsNoetherianObject N) ∧ G.IsSeparating

/-- `P` is a small object: `Hom(P, -)`, as a functor to abelian groups, preserves coproducts
(direct sums) indexed by `Type v`. -/
def IsSmallObject {C : Type u} [Category.{v} C] [Preadditive C] (P : C) : Prop :=
  ∀ ι : Type v, PreservesColimitsOfShape (Discrete ι) (preadditiveCoyoneda.obj (Opposite.op P))

/-- `C` has enough small projectives: there is a separating family (an `ObjectProperty`) of
projective small objects. -/
def HasEnoughSmallProjectives (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∃ G : ObjectProperty C, (∀ P, G P → Projective P ∧ IsSmallObject P) ∧ G.IsSeparating

/-- Let `A` be a Grothendieck category (`IsGrothendieckAbelian.{v}`) satisfying AB4*. If `A` is
locally noetherian, then `A` has enough small projective objects. -/
theorem main :
    ∀ (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A] [AB4Star A],
      IsLocallyNoetherian A → HasEnoughSmallProjectives A := by
  sorry

end OMA.S_mo_332681
