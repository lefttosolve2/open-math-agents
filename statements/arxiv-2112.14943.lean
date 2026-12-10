import Mathlib

/-!
# Is r!/r^r a jump for r-uniform hypergraphs?

Source: https://arxiv.org/abs/2112.14943
Credit: @petepp2

A real `α ∈ [0, 1)` is a jump for `r` if there is `c > 0` such that for every `ε > 0` and every
`t ≥ r` there is `n₀` such that every `r`-uniform hypergraph on `n ≥ n₀` vertices with at least
`(α + ε) C(n, r)` edges contains a subhypergraph on `t` vertices with at least `(α + c) C(t, r)`
edges (Erdős; equivalently, no Turán density lies in `(α, α + c)`).

Every `α ∈ [0, 1)` is a jump for `r = 2` (Erdős–Stone), and every `α ∈ [0, r!/r^r)` is a jump for
`r ≥ 3`. Frankl and Rödl showed non-jumps exist for `r ≥ 3`. Erdős's question, still open: is
`r!/r^r` a jump for `r ≥ 3`? We state the positive answer.
-/

namespace OMA.S_arxiv_2112_14943

/-- `α` is a jump for `r`-uniform hypergraphs. -/
def IsJump (r : ℕ) (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, r ≤ t → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ G : Finset (Finset (Fin n)), (∀ e ∈ G, e.card = r) →
      (α + ε) * (n.choose r : ℝ) ≤ G.card →
      ∃ S : Finset (Fin n), S.card = t ∧ (α + c) * (t.choose r : ℝ) ≤ (G.filter (· ⊆ S)).card

/-- arXiv 2112.14943 (Erdős's question): `r!/r^r` is a jump for every `r ≥ 3`. -/
theorem main : ∀ r : ℕ, 3 ≤ r → IsJump r ((r.factorial : ℝ) / (r : ℝ) ^ r) := by
  sorry

end OMA.S_arxiv_2112_14943
