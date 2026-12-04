import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2

-- Step opg-odd-cycle-transversal-in-triangle-free-graphs.R2.H1: hypothesis H1 of reduction R2
-- Take S empty. A cycle has length between 3 and the number of vertices (at most 4);
-- an odd one would be a triangle, impossible in a triangle-free graph.

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2.H1 := by
  show ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → Fintype.card V ≤ 4 →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length
  intro V _ G hG hcard
  classical
  refine ⟨∅, by simp; positivity, ?_⟩
  intro v c hc
  have hl3 := hc.isCircuit.three_le_length
  have hle : c.length ≤ Fintype.card V := by
    have := hc.support_nodup.length_le_card
    simpa [List.length_tail, SimpleGraph.Walk.length_support] using this
  by_contra hodd
  have hl : c.length = 3 := by
    rcases Nat.even_or_odd c.length with h | h
    · exact absurd h hodd
    · obtain ⟨k, hk⟩ := h; omega
  have hnd := hc.support_nodup
  cases c with
  | nil => simp at hl
  | cons h1 c =>
    cases c with
    | nil => simp at hl
    | cons h2 c =>
      cases c with
      | nil => simp at hl
      | cons h3 c =>
        cases c with
        | cons h4 c => simp at hl
        | nil =>
          have a1 := (SimpleGraph.deleteEdges_adj.mp h1).1
          have a2 := (SimpleGraph.deleteEdges_adj.mp h2).1
          have a3 := (SimpleGraph.deleteEdges_adj.mp h3).1
          apply hG {v, _, _}
          rw [SimpleGraph.is3Clique_triple_iff]
          exact ⟨a1, a3.symm, a2⟩
