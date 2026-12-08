import Mathlib

/-!
# Quiver and relations for group algebras of p-groups

Source: https://mathoverflow.net/questions/429669
Credit: @bufoproover

Let p be prime, G a finite p-group, and K a field of characteristic p.
The group algebra KG has a presentation as KQ/I with I admissible.

Question 1 asks whether such a presentation can always be chosen with
relations whose coefficients belong to {-1, 0, 1}. The source notes that
this is true when G is abelian.

Question 2 asks whether, more generally, every group algebra over an
algebraically closed field K is K-linearly Morita equivalent to such a
quotient KQ/I. There is no restriction on the characteristic of K or on
the group in this question. The two conjuncts record the affirmative
formulations of the source questions.

In both questions Q is a finite quiver, allowing loops and parallel arrows.
The path basis is indexed by the start vertex, end vertex, and directed
path, including one length-zero path at each vertex. Multiplication follows
the first path and then the second when they compose, and is zero otherwise.
The unit is the sum of the length-zero paths. For the arrow ideal J,
admissibility means J^n ⊆ I ⊆ J^2 for some natural number n ≥ 2.
The power J^n is represented by the ideal spanned by paths of length at
least n. The coefficient restriction is on some set of two-sided ideal
generators of I, not on every element of I. Coefficients are taken in K.
An isomorphism in Question 1 is an isomorphism of K-algebras; Morita
equivalence in Question 2 is a K-linear equivalence of module categories.
-/

namespace OMA.S_mo_429669

open scoped BigOperators

abbrev AllPaths (V : Type) [Quiver.{0} V] :=
  Σ a : V, Σ b : V, Quiver.Path a b

noncomputable def pathAlgebraRel (K : Type*) (V : Type) [CommRing K]
    [Quiver.{0} V] [Fintype V] :
    FreeAlgebra K (AllPaths V) → FreeAlgebra K (AllPaths V) → Prop := by
  classical
  let gen : AllPaths V → FreeAlgebra K (AllPaths V) := FreeAlgebra.ι K
  exact fun x y =>
    (x = 1 ∧ y = (∑ a : V, gen ⟨a, a, Quiver.Path.nil⟩)) ∨
    (∃ p q : AllPaths V, x = gen p * gen q ∧
      y = (if h : p.2.1 = q.1 then
        gen ⟨p.1, q.2.1, p.2.2.comp
          (cast (congrArg (fun a : V => Quiver.Path a q.2.1) h.symm) q.2.2)⟩
      else 0))

abbrev PathAlgebra (K : Type*) (V : Type) [CommRing K]
    [Quiver.{0} V] [Fintype V] :=
  RingQuot (pathAlgebraRel K V)

noncomputable def pathBasisElement (K : Type*) (V : Type) [CommRing K]
    [Quiver.{0} V] [Fintype V] (p : AllPaths V) : PathAlgebra K V :=
  RingQuot.mkAlgHom K (pathAlgebraRel K V) (FreeAlgebra.ι K p)

noncomputable def pathCombination (K : Type*) (V : Type) [CommRing K]
    [Quiver.{0} V] [Fintype V] (c : AllPaths V →₀ K) : PathAlgebra K V :=
  c.sum fun p a => a • pathBasisElement K V p

noncomputable def pathLengthIdeal (K : Type*) (V : Type) [CommRing K]
    [Quiver.{0} V] [Fintype V] (n : ℕ) : TwoSidedIdeal (PathAlgebra K V) :=
  TwoSidedIdeal.span {x | ∃ p : AllPaths V, n ≤ p.2.2.length ∧ x = pathBasisElement K V p}

abbrev BoundQuiverAlgebra (K : Type*) (V : Type) [CommRing K]
    [Quiver.{0} V] [Fintype V] (I : TwoSidedIdeal (PathAlgebra K V)) :=
  RingQuot (fun x y : PathAlgebra K V => x ∈ I ∧ y = 0)

def HasSignedPresentation.{u} (K : Type u) [Field K]
    (P : ∀ (A : Type u) [Ring A] [Algebra K A], Prop) : Prop :=
  ∃ (V : Type) (Q : Quiver.{0} V) (fV : Fintype V),
    letI : Quiver.{0} V := Q
    letI : Fintype V := fV
    (∀ a b : V, Finite (@Quiver.Hom V Q a b)) ∧
      ∃ S : Set (AllPaths V →₀ K),
        let I := TwoSidedIdeal.span (pathCombination K V '' S)
        (∀ c ∈ S, ∀ p, c p = -1 ∨ c p = 0 ∨ c p = 1) ∧
          (∃ n : ℕ, 2 ≤ n ∧ pathLengthIdeal K V n ≤ I ∧ I ≤ pathLengthIdeal K V 2) ∧
          P (BoundQuiverAlgebra K V I)

theorem main :
    (∀ (p : ℕ), p.Prime → ∀ (G : Type*) [Group G] [Finite G],
      IsPGroup p G → ∀ (K : Type*) [Field K] [CharP K p],
        HasSignedPresentation K (fun A [Ring A] [Algebra K A] =>
          Nonempty (MonoidAlgebra K G ≃ₐ[K] A))) ∧
    (∀ (G : Type*) [Group G] (K : Type*) [Field K] [IsAlgClosed K],
      HasSignedPresentation K (fun A [Ring A] [Algebra K A] =>
        IsMoritaEquivalent K (MonoidAlgebra K G) A)) := by
  sorry

end OMA.S_mo_429669
