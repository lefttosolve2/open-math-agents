import Mathlib

/-!
# MO 356736: if `n + φ(n)` divides `σ(n)`, is `n` a multiple of `6`?

Source: https://mathoverflow.net/questions/356736
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Computations of the divisibility `(n + φ(n)) ∣ σ(n)` found the solutions
`n = 2, 456, 828, 7584, 33462, 1357440, 1596048, 1964544, 19800384, 26211264, …`. Apart from
`2`, all of them are divisible by `6`. The question: if `n ≠ 2` and `(n + φ(n)) ∣ σ(n)`, is it
then necessarily true that `6 ∣ n`? We state the affirmative answer. (Checked: the solutions
below `3 · 10^6` are exactly the eight listed up to `1964544`.)

Conventions:
* `σ` is the sum of divisors `ArithmeticFunction.sigma 1` and `φ` is `Nat.totient`.
* `n` ranges over positive integers (for `n = 0` the conclusion holds trivially).
-/

namespace OMA.S_mo_356736

open ArithmeticFunction

/-- Every positive `n ≠ 2` with `(n + φ(n)) ∣ σ(n)` is divisible by `6`. -/
theorem main : ∀ n : ℕ, 0 < n → n ≠ 2 → (n + n.totient) ∣ sigma 1 n → 6 ∣ n := by
  sorry

end OMA.S_mo_356736
