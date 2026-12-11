import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1_H1_R1
import Mathlib

/-!
# Step `Erdos23…R1.H1.R1.H1.R1.H2.R1`: split on whether the graph has an edge

`H2` of that reduction: given a graph on `5n` vertices and a map `f : V → Fin 5` whose value changes by exactly
one across every edge, find a vertex set `S` with at most `n²` edges internal to `S`.

The split is by **whether `G` has any edge at all**, which is the first thing a proof of such a bound checks:

* `H1` — `G` is edgeless. Then the set of edges internal to `S` is empty for **every** `S`, in particular
  `S = ∅`, and `0 ≤ n²` closes the goal. No use of the colouring is needed.
* `H2` — `G` has an edge. Then the colouring hypothesis is non-vacuous: since adjacent colours differ by
  exactly `1`, the colours of any non-trivial component form a sub-path of `0—1—2—3—4`, and the counting
  argument that produces `S` with at most `n²` internal edges must use that structure.

The two branches are exhaustive and both inhabited (any edgeless graph, and any single edge), and the case is
decidable, so `main` supplies it by `by_cases`. This isolates the degenerate branch where the colouring
hypothesis carries no information.
-/

-- Reduction Erdos23.erdos_23.R1.H1.R1.H1.R1.H2.R1 of step Erdos23.erdos_23.R1.H1.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

/-- The edgeless case. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (n : ℕ) (_horder : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (f : V → Fin 5),
    (∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (¬ ∃ x y, G.Adj x y) →
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

/-- The case where the graph has an edge, so the colouring is non-vacuous. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (n : ℕ) (_horder : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (f : V → Fin 5),
    (∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∃ x y, G.Adj x y) →
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V _ n horder G f hf
  by_cases he : ∃ x y, G.Adj x y
  · exact h2 n horder G f hf he
  · exact h1 n horder G f hf he

end OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H2_R1
