import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-!
# The query complexity of computing a graph's pebbling number

Source: https://mathoverflow.net/questions/325147 (ACGT, 2019).
Credit: @MacChan1203

The question explicitly asks for lower limits on runtime. We measure input
access in the adjacency matrix model. Each probe reads one entry, with the
next probe chosen adaptively. This gives a time lower bound in any model
charging one unit per such read. The upper bounds count only reads, leaving
the internal cost of processing the graph unrestricted.

Graphs are finite, simple, undirected and connected. A pebbling move spends
two pebbles at one vertex and delivers one to a neighbor. For each target
separately we can start afresh from the given distribution. The threshold
uses at least k pebbles, equivalently exactly k since extra pebbles may
be ignored. The output is the actual minimum, not an approximation.
-/

namespace OMA.S_mo_325147

variable {V : Type} [DecidableEq V]

def move (c : V → ℕ) (x y v : V) : ℕ :=
  if v = x then c v - 2 else if v = y then c v + 1 else c v

inductive Can (G : SimpleGraph V) (t : V) : (V → ℕ) → Prop where
  | done {c} (h : 0 < c t) : Can G t c
  | step {c x y} (e : G.Adj x y) (h : 2 ≤ c x) (tail : Can G t (move c x y)) :
      Can G t c

variable [Fintype V]

def Enough (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (c : V → ℕ), k ≤ ∑ v, c v → ∀ t, Can G t c

/-- A deterministic decision tree of depth at most d for inputs satisfying P.
Each leaf must give a single valid pebbling number for every remaining input. -/
inductive Budget : (SimpleGraph V → Prop) → ℕ → Prop where
  | answer {P : SimpleGraph V → Prop} {d : ℕ} (a : ℕ)
      (ok : ∀ G, P G → ∀ k : ℕ, a ≤ k ↔ Enough G k) : Budget P d
  | ask {P : SimpleGraph V → Prop} {d : ℕ} (x y : V)
      (yes : Budget (fun G => P G ∧ G.Adj x y) d)
      (no : Budget (fun G => P G ∧ ¬G.Adj x y) d) : Budget P (d + 1)

/-- On n+1 vertices the optimal worst-case query count lies between
n choose 2 and (n+1) choose 2. The lower bound is exact even when a
universal vertex is given in advance. Option V labels that vertex none. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
    (Budget (fun G : SimpleGraph V => G.Connected) ((Fintype.card V).choose 2)) ∧
    (Budget (fun G : SimpleGraph (Option V) => G.IsUniversal none)
      ((Fintype.card V).choose 2)) ∧
    (∀ d, Budget (fun G : SimpleGraph (Option V) => G.IsUniversal none) d →
      (Fintype.card V).choose 2 ≤ d) ∧
    (∀ d, Budget (fun G : SimpleGraph (Option V) => G.Connected) d →
      (Fintype.card V).choose 2 ≤ d) := by
  sorry

end OMA.S_mo_325147
