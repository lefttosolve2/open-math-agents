import OMAReductions.R_Erdos64_erdos_64_R3

/-!
# The four-cycle case for Erdos 64, R3.H1

The conclusion asks for a cycle whose length is a power of two, `2 ^ k` with
`k >= 2`, so length four is the first case and it is the only case that is
free: a closed walk that is a cycle of length four is the theorem with
`k := 2`.

The cut separates that case from the rest. The first hypothesis is the graphs
that contain a four-cycle; the second is the graphs that contain none, which is
real structure to have, since with minimum degree at least three it pins the
girth to three or to at least five and puts the Moore bounds on the graph.
The other reductions at this node cut by degree structure (`R1`) and by the
biconnected counterexample and its separating pairs (`R2`), so this dimension
is free to work on in parallel with them.
-/

-- Credit: @DataCraftsmanAU

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3

/-- The graphs of the hypothesis that carry a four-cycle carry the conclusion. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The graphs of the hypothesis with no four-cycle carry the conclusion. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (¬∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- A graph either has a four-cycle or it does not. -/
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3.H1 := by
  intro hFour hNoFour V G hFin hDec hdeg hsep
  rcases Classical.em (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4) with h | h
  · exact hFour V G hdeg hsep h
  · exact hNoFour V G hdeg hsep h

end OMA.R_Erdos64_erdos_64_R3_H1_R3
