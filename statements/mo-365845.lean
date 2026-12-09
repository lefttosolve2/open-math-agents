import Mathlib

/-!
# Diophantine problem in n log n

Source: https://mathoverflow.net/questions/365845 (Kurisuto Asutora, 17 July 2020)

The question: *Let $x_n = n \log n$ for $n \geq 1$. What is a good upper bound for the number of
solutions $(n_1, n_2, n_3, n_4) \in \{1, \dots, N\}^4$ of
$|x_{n_1} - x_{n_2} + x_{n_3} - x_{n_4}| < \gamma$, say for $\gamma$ in the range $[1/N,1]$? ...
More specifially, is it true that the number of solutions is $\ll \gamma N^{3 + \varepsilon}$.*

`main` states the affirmative answer to the final, specific question.

Conventions:
* `log` is the natural logarithm, so `x n = n * Real.log n`.
* `solutionCount N γ` counts the quadruples `(n₁, n₂, n₃, n₄)` with every `nᵢ ∈ {1, …, N}` and
  `|x n₁ - x n₂ + x n₃ - x n₄| < γ` (strict inequality, as in the question).
* `≪ γ N^{3+ε}` is read in the usual way: for every `ε > 0` there is a constant `C`, depending only
  on `ε`, such that the count is at most `C · γ · N^{3+ε}` for all `N ≥ 1` and all real
  `γ ∈ [1/N, 1]`. Requiring the bound for all `N ≥ 1` rather than only for large `N` changes
  nothing: for each fixed `N` the count is at most `N⁴` and `γ N^{3+ε} ≥ N^{2+ε} > 0` on the range,
  so finitely many `N` are absorbed into `C`.
-/

namespace OMA.S_mo_365845

/-- The sequence `x n = n log n`. -/
noncomputable def x (n : ℕ) : ℝ := (n : ℝ) * Real.log n

/-- The number of `(n₁, n₂, n₃, n₄) ∈ {1, …, N}⁴` with `|x n₁ - x n₂ + x n₃ - x n₄| < γ`. -/
noncomputable def solutionCount (N : ℕ) (γ : ℝ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun p : ℕ × ℕ × ℕ × ℕ => |x p.1 - x p.2.1 + x p.2.2.1 - x p.2.2.2| < γ)).card

/-- The number of solutions is `≪_ε γ N^{3+ε}` uniformly for `γ ∈ [1/N, 1]`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ γ : ℝ, 1 / (N : ℝ) ≤ γ → γ ≤ 1 →
      (solutionCount N γ : ℝ) ≤ C * γ * (N : ℝ) ^ (3 + ε) := by
  sorry

end OMA.S_mo_365845
