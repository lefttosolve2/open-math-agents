import Mathlib

/-!
# Prime solutions of a³ + b³ + c³ = d³

Source: https://mathoverflow.net/questions/282904
Credit: @marcusbuffett

Question (MathOverflow 282904, 2017). Consider the equation `a³ + b³ + c³ = d³` with
`a, b, c, d` prime numbers and `0 < a < b < c`. A computer search over `c ≤ 2000` found the
solution `193³ + 461³ + 631³ = 709³`. Are there other solutions?

`main` states that there is a solution in primes `a < b < c`, `d` other than
`(193, 461, 631, 709)`.
-/

namespace OMA.S_mo_282904

theorem main : ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ a < b ∧ b < c ∧
    a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 ∧ (a, b, c, d) ≠ (193, 461, 631, 709) := by
  sorry

end OMA.S_mo_282904
