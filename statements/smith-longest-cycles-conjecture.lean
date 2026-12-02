import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-!
Smith's conjecture on intersections of longest cycles.
Catalogue: https://lefttosolve.com/p/smith-longest-cycles-conjecture
Source: https://arxiv.org/html/2609.20724#S1 (Conjecture 1.1).
-/

namespace OMA.S_smith_longest_cycles_conjecture

open SimpleGraph

/-- A graph has more than `k` vertices and stays connected after deleting fewer than `k`. -/
def VertexConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ removed : Finset (Fin n), removed.card < k →
    (G.induce ((removed : Set (Fin n))ᶜ)).Connected

def IsLongestCycle {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u) : Prop :=
  p.IsCycle ∧ ∀ (v : V) (q : G.Walk v v), q.IsCycle → q.length ≤ p.length

/-- Two longest cycles in a `k`-connected graph with `k ≥ 2` share at least `k` vertices. -/
theorem main :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      2 ≤ k →
      VertexConnected G k →
      ∀ (a b : Fin n) (p : G.Walk a a) (q : G.Walk b b),
        IsLongestCycle p →
        IsLongestCycle q →
        k ≤ Nat.card {v : Fin n // v ∈ p.support ∧ v ∈ q.support} := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
