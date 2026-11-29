import Mathlib

/-!
# MO 404849: Does `n ∣ σ(n²)` if `q^k n²` is an odd perfect number?

Source: https://mathoverflow.net/questions/404849
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `σ` be the sum of divisors. By Euler, an odd perfect number has the form `q^k n²` with the
special prime `q` satisfying `q ≡ k ≡ 1 (mod 4)` and `gcd(q, n) = 1`. The question: does
`n ∣ σ(n²)` hold whenever `q^k n²` is an odd perfect number with special prime `q`? (Numbers `n`
with `n ∣ σ(n²)` exist, e.g. `39, 793, 2379`; see OEIS A232354.) We state the affirmative answer.

Conventions:
* Perfect is Mathlib's `Nat.Perfect` (the proper divisors sum to the number, which is positive);
  `σ` is `ArithmeticFunction.sigma 1`.
* The Euler form is given by hypotheses: `q` prime, `q % 4 = 1`, `k % 4 = 1`, `q ∤ n`, and
  `N = q^k * n^2` odd and perfect.
-/

namespace OMA.S_mo_404849

open ArithmeticFunction

/-- If `q^k n²` is an odd perfect number in Euler form, then `n ∣ σ(n²)`. -/
theorem main : ∀ q k n : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → ¬ q ∣ n →
    Odd (q ^ k * n ^ 2) → (q ^ k * n ^ 2).Perfect → n ∣ sigma 1 (n ^ 2) := by
  sorry

end OMA.S_mo_404849
