import Mathlib

/-!
# Exactness of pure functors

Source: https://mathoverflow.net/questions/194826
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post asks for a proof of the lemma in Beilinson, MacPherson and Schechtman, Notes on
motivic cohomology, that a pure functor between mixed categories is exact, and asks whether
representations of the quiver with two vertices and one arrow give a counterexample.

Definitions, as in the post.
* A mixed category is a Q-linear abelian category C together with, for every object M, a
  finite increasing filtration i ↦ W M i (i an integer) of M by subobjects, such that
  (1) every morphism f : M ⟶ N is strictly compatible with the filtrations: the image of
      W M i under f equals the intersection of the image of f with W N i, for every i;
  (2) every graded quotient gr_i M = W M i / W M (i - 1) is semisimple;
  (3) all Hom spaces are finite-dimensional Q-vector spaces.
  This is the structure MixedStructure C. Finite means W M a = 0 and W M b = M for some
  integers a and b (by monotonicity, W M i is then 0 for i ≤ a and M for i ≥ b). The image
  of a subobject under f is Subobject.exists f, the image of f is imageSubobject f, the
  intersection is the infimum of subobjects, and gr_i M is the cokernel of the inclusion of
  W M (i - 1) into W M i.
* An object is semisimple if it is isomorphic to a finite direct sum (biproduct) of simple
  objects; the empty sum, a zero object, counts.
* An object M is pure of weight i if gr_j M = 0 for every integer j other than i, that is,
  M has at most one nonzero graded quotient, namely gr_i M.
* A pure functor F : C ⥤ D between mixed categories is an additive functor such that F M is
  pure of weight i whenever M is pure of weight i.
* F is exact if it sends every short exact sequence of C to a short exact sequence of D.

main states the lemma as asked: for all mixed categories C and D (objects and morphisms in
arbitrary universes) and every pure functor F : C ⥤ D, F is exact. In Lean, Q-linear abelian
is Abelian C with Linear ℚ C, additive is Functor.Additive, and a short exact sequence is a
ShortComplex S with S.ShortExact, whose image under F is S.map F. The suggested
counterexample in the post is not part of the statement.
-/

namespace OMA.S_mo_194826

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

/-- X is semisimple: it is isomorphic to a finite biproduct of simple objects. -/
def IsSemisimpleObj {C : Type u} [Category.{v} C] [Abelian C] (X : C) : Prop :=
  haveI := Abelian.hasFiniteBiproducts (C := C)
  ∃ (n : ℕ) (S : Fin n → C), (∀ k, Simple (S k)) ∧ Nonempty (X ≅ ⨁ S)

/-- A weight filtration making the Q-linear abelian category C a mixed category. -/
structure MixedStructure (C : Type u) [Category.{v} C] [Abelian C] [Linear ℚ C] where
  /-- the weight filtration of each object -/
  W : ∀ M : C, ℤ → Subobject M
  /-- the filtration is increasing -/
  monotone : ∀ M : C, Monotone (W M)
  /-- the filtration is finite -/
  finite : ∀ M : C, ∃ a b : ℤ, W M a = ⊥ ∧ W M b = ⊤
  /-- every morphism is strictly compatible with the filtrations -/
  strict : ∀ {M N : C} (f : M ⟶ N) (i : ℤ),
    (Subobject.exists f).obj (W M i) = imageSubobject f ⊓ W N i
  /-- every graded quotient W M i / W M (i - 1) is semisimple -/
  semisimple : ∀ (M : C) (i : ℤ),
    IsSemisimpleObj (cokernel (Subobject.ofLE (W M (i - 1)) (W M i) (monotone M (by omega))))
  /-- Hom spaces are finite-dimensional over Q -/
  finiteDimensional : ∀ M N : C, FiniteDimensional ℚ (M ⟶ N)

namespace MixedStructure

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℚ C] (W : MixedStructure C)

/-- The graded quotient gr_i M = W M i / W M (i - 1). -/
noncomputable def gr (M : C) (i : ℤ) : C :=
  cokernel (Subobject.ofLE (W.W M (i - 1)) (W.W M i) (W.monotone M (by omega)))

/-- M is pure of weight i: every graded quotient other than gr_i M is zero. -/
def IsPure (M : C) (i : ℤ) : Prop :=
  ∀ j : ℤ, j ≠ i → IsZero (W.gr M j)

end MixedStructure

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℚ C] (WC : MixedStructure C)
      (D : Type u') [Category.{v'} D] [Abelian D] [Linear ℚ D] (WD : MixedStructure D)
      (F : C ⥤ D) [F.Additive],
      (∀ (M : C) (i : ℤ), WC.IsPure M i → WD.IsPure (F.obj M) i) →
      ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact := by
  sorry

end OMA.S_mo_194826
