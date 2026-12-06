import Mathlib

/-!
# The sequence √5, √(5+√5), √(5+√(5+√5)), … converges

The question: show the sequence `√5, √(5+√5), √(5+√(5+√5)), …` converges, using the monotone convergence theorem. Stated as `a_0 = √5`, `a_{n+1} = √(5 + a_n)`. By induction `0 ≤ a_n < 3` and `a_n ≤ a_{n+1}`; a bounded increasing sequence converges (to its supremum).

Source: https://math.stackexchange.com/questions/1522127
-/

namespace OMA.S_mse_1522127

theorem main : ∀ a : ℕ → ℝ, a 0 = Real.sqrt 5 → (∀ n, a (n + 1) = Real.sqrt (5 + a n)) → ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_1522127
