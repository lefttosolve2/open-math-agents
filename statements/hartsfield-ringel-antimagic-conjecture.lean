import Mathlib

/-!
# Hartsfield–Ringel antimagic graph conjecture

Source: https://arxiv.org/abs/2603.02956
Credit: @mwhuss

A graph with m edges is antimagic if its edges can be labelled bijectively with 1,…,m
so that the vertex sums (the sum of the labels of the edges incident to a vertex) are
pairwise distinct. Conjecture (Hartsfield and Ringel, 1990): every connected graph
other than K₂ is antimagic.
-/

namespace OMA.S_hartsfield_ringel_antimagic_conjecture

/-- The sum of the labels of the edges of `G` incident to the vertex `v`. -/
noncomputable def sumAt (V : Type*) (G : SimpleGraph V) [Fintype G.edgeSet] (f : G.edgeSet → ℕ) (v : V) : ℕ :=
  open Classical in
  ∑ e ∈ (Finset.univ : Finset G.edgeSet), if Sym2.Mem v (↑e : Sym2 V) then f e else 0

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet],
    G.Connected →
    ¬(Fintype.card V = 2 ∧ Fintype.card G.edgeSet = 1) →
    ∃ f : G.edgeSet → ℕ,
      Set.range f = setOf (fun k => 1 ≤ k ∧ k ≤ Fintype.card G.edgeSet) ∧
        (∀ v w : V, v ≠ w → sumAt V G f v ≠ sumAt V G f w) := by
  sorry

end OMA.S_hartsfield_ringel_antimagic_conjecture
