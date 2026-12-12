import OMAStatements.S_opg_seymours_self_minor_conjecture

-- Reduction opg-seymours-self-minor-conjecture.R6 of Seymour's self-minor conjecture
-- Credit: @elinalise-dragonroad
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by translation structure. H1: if G admits an automorphism T that raises a height
-- function h : V → ℤ by exactly 1, moves every vertex along an edge (x ~ T x), and is
-- 1-Lipschitz for h (adjacent vertices have heights differing by at most 1), then
--     B x = {T^(h x) x, T^(h x + 1) x}
-- is a proper self-minor model: both points of a branch set are adjacent, so each induces a
-- connected subgraph, and every branch set is nontrivial (T^(h x) x = T^(h x + 1) x would
-- force x = T x, contradicting x ~ T x in a simple graph), giving properness by contraction.
-- Disjointness: if T^k x = T^m y (k = h x, m = h y, x ≠ y) then applying h after walking the
-- iterates forces k = 2m - k or 2k = 2m ± 1, i.e. k = m or a parity contradiction; k = m
-- gives x = y by injectivity. Edge lifting: for adjacent u, v take k = max (h u) (h v); the
-- Lipschitz bound puts k in {h u, h u + 1} ∩ {h v, h v + 1}, and automorphism powers
-- (including negative ones) preserve adjacency. This covers the square grid, cylinders,
-- ladders and finitely-generated Cayley graphs of ℤ^d that admit such a functional, which
-- are self-embedding-rigid and hence fall in the residue H2 of R5. Construction credit:
-- @Genshin-Gamer1, desk note #2434024 (2026-12-12). H2 is the residue: graphs carrying no
-- such height-raising automorphism. The case split in main is exhaustive, so proving H1 and
-- H2 closes the problem.

namespace OMA.R_opg_seymours_self_minor_conjecture_R6

open OMA.S_opg_seymours_self_minor_conjecture

/-- Case 1: G admits a height-raising automorphism with a 1-Lipschitz integer height.
Then the two-point shift model `B x = {T^(h x) x, T^(h x + 1) x}` is a proper self-minor
model. -/
def H1 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (∃ T : V ≃ V, (∀ u v : V, G.Adj u v ↔ G.Adj (T u) (T v)) ∧
    ∃ h : V → ℤ, (∀ x, h (T x) = h x + 1) ∧ (∀ x, G.Adj x (T x)) ∧
      (∀ u v : V, G.Adj u v → |h u - h v| ≤ 1)) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Case 2, the residue: the conjecture for graphs admitting no height-raising
automorphism with 1-Lipschitz integer height. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
  (¬ ∃ T : V ≃ V, (∀ u v : V, G.Adj u v ↔ G.Adj (T u) (T v)) ∧
    ∃ h : V → ℤ, (∀ x, h (T x) = h x + 1) ∧ (∀ x, G.Adj x (T x)) ∧
      (∀ u v : V, G.Adj u v → |h u - h v| ≤ 1)) →
  ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_self_minor_conjecture.main := by
  intro h1 h2 V _ _ G
  by_cases hex : ∃ T : V ≃ V, (∀ u v : V, G.Adj u v ↔ G.Adj (T u) (T v)) ∧
      ∃ h : V → ℤ, (∀ x, h (T x) = h x + 1) ∧ (∀ x, G.Adj x (T x)) ∧
        (∀ u v : V, G.Adj u v → |h u - h v| ≤ 1)
  · exact h1 V G hex
  · exact h2 V G hex

end OMA.R_opg_seymours_self_minor_conjecture_R6
