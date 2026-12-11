import Mathlib

/-!
# What are the best bounds to date on the maximum girth of a cubic graph?

Source: https://mathoverflow.net/questions/141883
Credit: @zhoubobby

The question recalls that there are `k`-regular graphs on `n` vertices with girth
`(4/3) log_{k-1} n` (Lubotzky, Phillips, Sarnak), while a counting argument shows the
girth is never more than `2 log_{k-1} n`. It asks, for cubic graphs (`k = 3`, so the
logarithm is to base `2`) and only for the asymptotics as `n → ∞`, whether either
constant `4/3` or `2` can be improved.

Reading used here: with `g(n)` the largest girth of a cubic graph on `n` vertices, the
known bounds say `4/3 ≤ limsup g(n) / log₂ n ≤ 2`. The constant `4/3` is improved when
there is `c > 4/3` with cubic graphs of girth at least `c log₂ n` for infinitely many `n`;
the constant `2` is improved when there is `c < 2` such that, for all large `n`, every
cubic graph on `n` vertices has girth at most `c log₂ n`. The statement is the
disjunction of the two. Graphs are finite simple graphs on `Fin n`; Mathlib's `girth`
is the length of a shortest cycle (every finite cubic graph with a vertex has a cycle).
-/

namespace OMA.S_mo_141883

open scoped Classical

/-- At least one of the two asymptotic constants `4/3` (lower) and `2` (upper) for the
maximum girth of cubic graphs on `n` vertices, measured against `log₂ n`, can be improved. -/
theorem main :
    (∃ c : ℝ, 4 / 3 < c ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 ∧
        c * Real.logb 2 n ≤ (G.girth : ℝ)) ∨
    (∃ c : ℝ, c < 2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 →
        (G.girth : ℝ) ≤ c * Real.logb 2 n) := by
  sorry

end OMA.S_mo_141883
