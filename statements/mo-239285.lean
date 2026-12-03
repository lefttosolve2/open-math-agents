import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions

open Set Filter Topology

namespace OMA.S_mo_239285

/-!
# A non-locally compact closed permutation group with no SAP presentation

Source: https://mathoverflow.net/questions/239285/

This answers the first of the two questions. The topology is the topology of
pointwise convergence on permutations of the discrete natural numbers.
A faithful permutation action of the counterexample always has a point
algebraic over a distinct point. In the automorphism action of a Fraïssé
limit in the relational setting of the source with strong amalgamation this
is impossible. Strongly amalgamate
arbitrarily many finite copies of the two-point substructure over the first
point, embed the resulting finite substructure in the limit, and apply
ultrahomogeneity to realize the copies by automorphisms fixing the first
point. This is the standard equivalence of strong amalgamation and trivial
algebraic closure (Cameron, *Oligomorphic permutation groups*, 2.15, also
quoted in https://mathoverflow.net/questions/127284/). The obstruction
therefore rules out even an abstract group isomorphism.
-/


abbrev permutationTopology : TopologicalSpace (Equiv.Perm ℕ) :=
  TopologicalSpace.induced (fun g : Equiv.Perm ℕ => (g : ℕ → ℕ))
    (@Pi.topologicalSpace ℕ (fun _ => ℕ) (fun _ => inferInstance))

/-- Some point stabilizer has a finite orbit containing a different point. -/
def HasAlgebraicity (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ x y : X, x ≠ y ∧
    (Set.range (fun g : {g : G // g • x = x} => (g : G) • y)).Finite

local instance : TopologicalSpace (Equiv.Perm ℕ) := permutationTopology

theorem main :
    ∃ G : Subgroup (Equiv.Perm ℕ), IsClosed (G : Set (Equiv.Perm ℕ)) ∧
      ¬ LocallyCompactSpace G ∧
      ∀ (X : Type*) [MulAction G X] [FaithfulSMul G X], HasAlgebraicity G X
    := by
  sorry

end OMA.S_mo_239285
