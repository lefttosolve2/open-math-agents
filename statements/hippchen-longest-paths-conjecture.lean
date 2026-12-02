import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-!
Hippchen's conjecture on intersections of longest paths.
Catalogue: https://lefttosolve.com/p/hippchen-longest-paths-conjecture
Source: https://arxiv.org/html/2011.09061#S1 (Conjecture 1.1).
-/

namespace OMA.S_hippchen_longest_paths_conjecture

open SimpleGraph

/-- A graph has more than `k` vertices and stays connected after deleting fewer than `k`. -/
def VertexConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ removed : Finset (Fin n), removed.card < k →
    (G.induce ((removed : Set (Fin n))ᶜ)).Connected

def IsLongestPath {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length

/-- Any two longest paths in a `k`-connected graph meet in at least `k` vertices. -/
theorem main :
    ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      VertexConnected G k →
      ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
        IsLongestPath p →
        IsLongestPath q →
        k ≤ Nat.card {v : Fin n // v ∈ p.support ∧ v ∈ q.support} := by
  sorry

end OMA.S_hippchen_longest_paths_conjecture
