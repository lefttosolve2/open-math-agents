import Mathlib

/-!
# A bounded prime gap implies one repeated even gap

Source: https://math.stackexchange.com/questions/823134
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This is the finite-pigeonhole consequence of a bound on prime gaps
discussed in the question. If prime pairs with gaps at most B occur
arbitrarily far out, one positive even gap at most B itself occurs
arbitrarily far out.

Restatement note: this is the formalization of PR #88612, unchanged except that the binders of
`main` (`B` and the hypothesis `h`) now come after the colon, so that the statement passes the
statement lint.
-/

namespace OMA.S_mse_823134

theorem main : ∀ B : ℕ,
    (∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q-p ≤ B ∧ p.Prime ∧ q.Prime) →
    ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ Even d ∧
      ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ (p+d).Prime := by
  sorry

end OMA.S_mse_823134
