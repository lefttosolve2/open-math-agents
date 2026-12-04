import Mathlib

/-!
# Smith conjecture: two longest cycles in a k-connected graph share k vertices

Source: https://arxiv.org/abs/2609.20724
Credit: @yuan3170-netizen

Statement of Smith conjecture as recorded by Groetschel: for every k >= 2, any two
longest cycles of a k-vertex-connected graph have at least k vertices in common.
-/

namespace OMA.S_smith_longest_cycles_conjecture

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph is k-vertex-connected when it has more than k vertices and deleting any
set of fewer than k vertices leaves a connected graph. -/
def IsKVertexConnected (k : Nat) (G : SimpleGraph V) : Prop :=
  k + 1 <= Fintype.card V ∧
    ∀ S : Finset V, S.card < k →
      (G.induce {v : V | v ∉ (S : Set V)}).Connected

/-- A closed walk is a longest cycle when it is a cycle and no cycle in the graph is longer. -/
def IsLongestCycle {G : SimpleGraph V} {v : V} (C : G.Walk v v) : Prop :=
  C.IsCycle ∧ ∀ (w : V) (D : G.Walk w w), D.IsCycle → D.length <= C.length

/-- Smith conjecture. -/
theorem main :
    ∀ (k : Nat), 2 <= k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKVertexConnected k G →
      ∀ (c1 c2 : V) (C1 : G.Walk c1 c1) (C2 : G.Walk c2 c2),
        IsLongestCycle C1 → IsLongestCycle C2 →
        k <= (C1.support.toFinset ∩ C2.support.toFinset).card := by
  sorry

end OMA.S_smith_longest_cycles_conjecture
