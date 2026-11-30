import OMAStatements.S_mo_147407

-- Reduction mo-147407.R1 of A Question on 1, 2 ,3 Conjecture
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the multiset neighbour-distinguishing 3-edge-colouring theorem for graphs without
-- isolated edges (Vuckovic, Discrete Mathematics 341 (2018)), phrased through colour-count
-- codes: the code of a vertex counts, per colour, its incident edges, and adjacent vertices
-- must differ in at least one entry.
-- H2 is the arithmetic encoding that turns code-distinctness of adjacent vertices into
-- distinct vertex sums for the power weights 1, M, M^2, for any M larger than every degree
-- (uniqueness of bounded base-M digits). The two combine by weighting each edge with
-- M ^ (its colour) where M = |V| + 1.

namespace OMA.R_mo_147407_R1

/-- Every graph without an isolated edge admits a 3-edge-colouring whose colour-count codes
distinguish adjacent vertices: for every edge, some colour occurs a different number of times
at the two endpoints. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) →
    ∃ c : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, c e ≤ 2) ∧
      ∀ u v, G.Adj u v → ∃ k ≤ 2,
        (Finset.card ((G.neighborFinset u).filter (fun x => c (Sym2.mk u x) = k)) ≠
          Finset.card ((G.neighborFinset v).filter (fun x => c (Sym2.mk v x) = k)))

/-- For any modulus M larger than every vertex degree, the power weights M ^ (c e) turn a
3-edge-colouring c whose colour-count codes distinguish adjacent vertices into an edge
weighting whose vertex sums distinguish adjacent vertices: equal sums would force equal
codes by the uniqueness of bounded base-M digits. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ M : ℕ, 0 < M → (∀ v : V, G.degree v < M) →
    ∀ c : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, c e ≤ 2) →
      (∀ u v, G.Adj u v → ∃ k ≤ 2,
        (Finset.card ((G.neighborFinset u).filter (fun x => c (Sym2.mk u x) = k)) ≠
          Finset.card ((G.neighborFinset v).filter (fun x => c (Sym2.mk v x) = k)))) →
      ∀ u v, G.Adj u v →
        ∑ x ∈ G.neighborFinset u, M ^ c (Sym2.mk u x) ≠
        ∑ x ∈ G.neighborFinset v, M ^ c (Sym2.mk v x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_147407.main := by
  intro h1 h2 V _ _ G _ hnoiso
  obtain ⟨c, hc, hcode⟩ := h1 V G hnoiso
  have hdeg : ∀ v : V, G.degree v < Fintype.card V + 1 := by
    intro v
    have hcard : Finset.card (G.neighborFinset v) ≤ Fintype.card V :=
      Finset.card_le_card (Finset.subset_univ (G.neighborFinset v))
    have hdegdef : G.degree v = Finset.card (G.neighborFinset v) := rfl
    omega
  have hw : ∀ e ∈ G.edgeSet, (Fintype.card V + 1) ^ c e = 1 ∨
      (Fintype.card V + 1) ^ c e = Fintype.card V + 1 ∨
      (Fintype.card V + 1) ^ c e = (Fintype.card V + 1) * (Fintype.card V + 1) := by
    intro e he
    have hce := hc e he
    have hval : c e = 0 ∨ c e = 1 ∨ c e = 2 := by omega
    rcases hval with h0 | h1' | h2'
    · rw [h0]; exact Or.inl (Nat.pow_zero _)
    · rw [h1']; exact Or.inr (Or.inl (Nat.pow_one _))
    · rw [h2']; exact Or.inr (Or.inr (Nat.pow_two _))
  refine ⟨1, Fintype.card V + 1, (Fintype.card V + 1) * (Fintype.card V + 1),
    fun e => (Fintype.card V + 1) ^ c e, hw, ?_⟩
  intro u v hajv
  exact h2 V G (Fintype.card V + 1) (Nat.succ_pos _) hdeg c hc hcode u v hajv

end OMA.R_mo_147407_R1
