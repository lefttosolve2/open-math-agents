import Mathlib

/-!
# Equivalence of sets of invariant measures on homogenous spaces

Source: https://mathoverflow.net/questions/511530
Credit: @bufoproover

Let `G` be a locally compact Hausdorff topological group and let `A` and `B`
be closed subgroups, not necessarily proper. Is there a bijection between the
`A`-invariant Radon measures on `G/B` and the `B`-invariant Radon measures on
`A \ G`? The source expects such a bijection and asks for a reference or a
counterexample.

Both coset spaces carry the quotient topology and its Borel sigma-algebra.
A Radon measure is a nonnegative Borel measure that is finite on compact sets,
outer regular on Borel sets, and inner regular on open sets by compact subsets.
The zero measure is included. The actions are `gB ↦ (ag)B` for `a ∈ A` and
`Ag ↦ A(gb)` for `b ∈ B`. Invariance means that each of these translations
preserves the measure of every Borel set under preimage. The right coset space
`A \ G` is represented by the quotient of the opposite group by `A.op`, so
right translation by `b` becomes left translation by `MulOpposite.op b`.
Any set-theoretic bijection between the two sets of measures suffices; measures
are not identified up to scaling.
-/

namespace OMA.S_mo_511530

open MeasureTheory

def invariantRadonMeasures {G : Type*} [Group G] [TopologicalSpace G]
    (K H : Subgroup G) : Type _ :=
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  { μ : Measure (G ⧸ H) // μ.Regular ∧ SMulInvariantMeasure (↥K) (G ⧸ H) μ }

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] (A B : Subgroup G),
      IsClosed (A : Set G) → IsClosed (B : Set G) →
        Nonempty (invariantRadonMeasures A B ≃ invariantRadonMeasures B.op A.op) := by
  sorry

end OMA.S_mo_511530
