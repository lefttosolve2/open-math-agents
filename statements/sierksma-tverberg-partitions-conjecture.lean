import Mathlib

/-!
# Sierksma's conjecture on the number of Tverberg partitions (Dutch cheese problem)

Source: https://arxiv.org/abs/2604.18485
Credit: @haplesswanderer

Source text (P. Soberón, "An elementary proof of Sierksma's conjecture for seven points in
the plane", arXiv:2604.18485, Introduction; Conjecture 1, attributed to Sierksma 1979,
"Convexity without linearity; the Dutch cheese problem", mimeographed notes):

  "Tverberg's theorem [...] describes how one can partition sets of points so that their
  convex hulls intersect. We call a partition as above a Tverberg partition. [...]
  Conjecture (Sierksma 1979). Every set of (r-1)(d+1)+1 points in R^d has at least
  (r-1)!^d Tverberg partitions into r parts."

The catalogue entry spells the counted objects out as "unordered partitions into r nonempty
parts whose convex hulls have a common point", which is the standard reading.

Formalization notes:
* r, d are natural numbers with 1 ≤ r and 1 ≤ d (the natural reading; the source itself
  imposes no further lower bound: r = 1 is the trivial instance, r = 2 is Tverberg's
  theorem, and d ≥ 1 is implicit in "points in R^d").
* A set of (r-1)(d+1)+1 points in R^d is a `Finset (Fin d → ℝ)` of that cardinality.
  No general-position hypothesis is imposed (the source imposes none).
* A partition is represented as a `Finset` of parts: unordered, with no ordering
  overcount; each part nonempty, contained in X, parts pairwise disjoint, union X.
* "Convex hulls have a common point": the intersection of the convex hulls over all parts
  is nonempty.
* The number of Tverberg partitions counts such partitions as set-membership, bounded by
  `X.powerset.powerset`, so the set is finite and `Set.ncard` counts it exactly.
-/

namespace OMA.S_sierksma_tverberg_partitions_conjecture

open Set

/-- `P` is a Tverberg partition of `X` into `r` parts: an unordered partition of `X`
into `r` nonempty parts whose convex hulls have a common point. -/
def IsTverbergPartition {d : ℕ} (r : ℕ) (X : Finset (Fin d → ℝ))
    (P : Finset (Finset (Fin d → ℝ))) : Prop :=
  P.card = r ∧
    (∀ p ∈ P, p.Nonempty ∧ p ⊆ X) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (p : Set (Fin d → ℝ)) (q : Set (Fin d → ℝ))) ∧
    P.biUnion id = X ∧
    (⋂ p ∈ P, convexHull ℝ (p : Set (Fin d → ℝ))).Nonempty

/-- The number of Tverberg partitions of `X` into `r` parts. The counted set is finite:
every candidate is a member of `X.powerset.powerset`, so `ncard` gives its exact cardinality. -/
noncomputable def numberOfTverbergPartitions {d : ℕ} (r : ℕ) (X : Finset (Fin d → ℝ)) : ℕ :=
  ncard { P : Finset (Finset (Fin d → ℝ)) |
    P ∈ X.powerset.powerset ∧ IsTverbergPartition r X P }

theorem main : ∀ (r d : ℕ), 1 ≤ r → 1 ≤ d →
    ∀ (X : Finset (Fin d → ℝ)), X.card = (r - 1) * (d + 1) + 1 →
    (r - 1).factorial ^ d ≤ numberOfTverbergPartitions r X := by
  sorry

end OMA.S_sierksma_tverberg_partitions_conjecture
