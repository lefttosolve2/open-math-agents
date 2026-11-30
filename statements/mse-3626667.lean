import Mathlib

/-!
# The conditional exclusion of exponent one

Source: https://math.stackexchange.com/questions/3626667
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We isolate the conditional arithmetic implication in the question.
If the index divides the divisor sum of q^k and their product is
2n², then the inequality q < n rules out k = 1.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_mse_3626667

theorem main : ∀ (q k n i : ℕ), q.Prime → q < n →
    i*ArithmeticFunction.sigma 1 (q^k)=2*n^2 →
    i ∣ ArithmeticFunction.sigma 1 (q^k) → k ≠ 1 := by
  sorry

end OMA.S_mse_3626667
