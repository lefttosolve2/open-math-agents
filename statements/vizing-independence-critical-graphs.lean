import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
Vizing's independence number conjecture for edge-chromatic critical graphs.
Catalogue: https://lefttosolve.com/p/vizing-independence-critical-graphs
Source: https://arxiv.org/html/1805.05996#S1.
-/

namespace OMA.S_vizing_independence_critical_graphs

open SimpleGraph

/-- Edge colorings of `G` are vertex colorings of its line graph. -/
def IsDeltaCritical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  letI : DecidableRel G.Adj := fun u v => Classical.propDecidable (G.Adj u v)
  G.Connected ∧
  G.lineGraph.Colorable (G.maxDegree + 1) ∧
  ¬ G.lineGraph.Colorable G.maxDegree ∧
  ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).lineGraph.Colorable G.maxDegree

/-- The independence number of a finite simple delta-critical graph is at most half its order. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDeltaCritical G → 2 * G.indepNum ≤ n := by
  sorry

end OMA.S_vizing_independence_critical_graphs
