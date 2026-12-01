import Mathlib

/-!
# A question about connected inner limiting sets

Source: https://mathoverflow.net/questions/33928
Credit: ＠StanislavHronek94
Problem by Garabed Gulbenkian (MathOverflow; CC BY-SA 3.0).

The question: *Let M be a finite-dimensional Euclidean space or an infinite-dimensional separable
Banach space. An inner limiting subset of M is a countable intersection of open subsets of
M-these sets are usually called "G-delta" sets nowadays. Does every infinite connected inner
limiting subset of M contain an infinite connected proper subset H and a point p that is not a
limit point of H?* This file states the affirmative answer.

Conventions: `M : Type` is any separable real Banach space. This covers both of the source's
cases: the statement is purely topological, and a finite-dimensional Euclidean space is a
separable Banach space (every finite-dimensional separable Banach space is linearly homeomorphic
to one). An inner limiting set is `IsGδ S`. The set `S` *contains* `H` and `p`: `H ⊆ S`,
`H ≠ S` (proper), `H` infinite and connected (`IsConnected`), and `p ∈ S`. A limit point of `H`
is a point `p` with `p ∈ closure (H \ {p})`; `p` itself may or may not belong to `H`.
-/

namespace OMA.S_mo_33928

theorem main : ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    [TopologicalSpace.SeparableSpace M] (S : Set M),
    IsGδ S → S.Infinite → IsConnected S →
    ∃ H : Set M, H ⊆ S ∧ H ≠ S ∧ H.Infinite ∧ IsConnected H ∧
      ∃ p ∈ S, p ∉ closure (H \ {p}) := by
  sorry

end OMA.S_mo_33928
