import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-!
Alspach's conjecture on Hamilton decompositions of finite abelian Cayley graphs.
Catalogue: https://lefttosolve.com/p/alspach-hamilton-decomposition-abelian-cayley
Source: https://arxiv.org/html/1709.09463#S1 (Conjecture 1).
-/

namespace OMA.S_alspach_hamilton_decomposition_abelian_cayley

open SimpleGraph

/-- A cycle containing every vertex of the ambient graph. -/
structure SpanningCycle {V : Type*} (G : SimpleGraph V) where
  start : V
  walk : G.Walk start start
  isCycle : walk.IsCycle
  spans : ∀ v, v ∈ walk.support

/-- Every edge is in exactly one of the `k` spanning cycles. -/
def HasHamiltonDecomposition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ cycles : Fin k → SpanningCycle G,
    ∀ e ∈ G.edgeSet, ∃! i, e ∈ (cycles i).walk.edgeSet

/-- Each finite connected `2k`-regular abelian Cayley graph has a Hamilton decomposition. -/
theorem main :
    ∀ (A : Type*) [Finite A] [AddCommGroup A] (S : Set A) (k : ℕ),
      (addCayley S).Connected →
      (∀ v, Nat.card ((addCayley S).neighborSet v) = 2 * k) →
      HasHamiltonDecomposition (addCayley S) k := by
  sorry

end OMA.S_alspach_hamilton_decomposition_abelian_cayley
