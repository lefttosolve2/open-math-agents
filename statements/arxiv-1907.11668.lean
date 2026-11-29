import Mathlib

/-!
# Partition of a subset into two directed cycles with partial degrees

Source: https://arxiv.org/abs/1907.11668
(Partition of a Subset into Two Directed Cycles with Partial Degrees, Hong Wang)
Credit: @faddat

From the abstract. Let D = (V, A) be a directed graph of order n ≥ 6. Let W be a subset
of V with |W| ≥ 6. Suppose that every vertex of W has degree at least (3n - 3)/2 in D.
Then for any integer partition |W| = n_1 + n_2 with n_1 ≥ 3 and n_2 ≥ 3, D contains two
disjoint directed cycles C_1 and C_2 such that |V(C_1) ∩ W| = n_1 and |V(C_2) ∩ W| = n_2.
This is Theorem FF of the paper, proved in its Section 3, and it is the target here: the
paper proves exactly this two-cycle statement, while the k ≥ 3 analogue stated in the same
abstract is a conjecture, still open (it implies Wang's conjecture on disjoint directed
triangles in digraphs of order 3k with minimum degree at least (3n - 3)/2), so it cannot
be the target of a problem of kind known. Inside the proof the degree condition is written
as a(x) ≥ (3n - 2 - λ_m)/2 with λ_m = 1 for odd m and λ_m = 0 for even m; for integral
degrees this is equivalent to (3n - 3)/2, that is, to 3 * n - 3 ≤ 2 * deg.

Conventions. A directed graph has no loops and no parallel arcs, but may contain both
arcs (u, v) and (v, u). The degree of a vertex is its in-degree plus its out-degree.
Disjoint means vertex-disjoint. Since n_1 ≥ 3 and n_2 ≥ 3, the partition |W| = n_1 + n_2
forces |W| ≥ 6, so the abstract's |W| ≥ 6 holds automatically.
-/

namespace OMA.S_arxiv_1907_11668

/-- The degree (in-degree plus out-degree) of `v` in the digraph `D`. -/
noncomputable def deg {n : ℕ} (D : Fin n → Fin n → Prop) (v : Fin n) : ℕ :=
  Set.ncard {w : Fin n | D v w} + Set.ncard {w : Fin n | D w v}

/-- The list `c` of vertices is a directed cycle of `D`: its vertices are distinct, there
are at least two of them, consecutive vertices are joined by arcs, and the last is joined
to the first. -/
def IsDirectedCycle {n : ℕ} (D : Fin n → Fin n → Prop) (c : List (Fin n)) : Prop :=
  c.Nodup ∧ 2 ≤ c.length ∧ List.Chain' D c ∧
    ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, D a b

/-- Theorem FF of the source: the two-cycle case that the paper proves. -/
theorem main : ∀ (n : ℕ) (D : Fin n → Fin n → Prop) (W : Finset (Fin n)),
    6 ≤ n → (∀ v, ¬ D v v) → (∀ w ∈ W, 3 * n - 3 ≤ 2 * deg D w) →
    ∀ n1 n2 : ℕ, 3 ≤ n1 → 3 ≤ n2 → n1 + n2 = W.card →
    ∃ cycles : List (List (Fin n)),
      List.Forall₂ (fun c p => IsDirectedCycle D c ∧ (c.toFinset ∩ W).card = p) cycles [n1, n2] ∧
      cycles.Pairwise List.Disjoint := by
  sorry

end OMA.S_arxiv_1907_11668
