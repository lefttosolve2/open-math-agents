import Mathlib

/-!
# Fifth powers in Fibonacci sums at distance five: the reduction to two quintic equations

Source: https://arxiv.org/abs/2611.19995, Section 1 (recurrence identity), Section 5 and
Lemma 2.1 (K. Song).

The paper studies `F_{n+5} + F_n = y^5` in positive integers `n, y`. With `S_n = F_{n+5} + F_n`
(which satisfies the Fibonacci recurrence), the identity `(2 S_{n+1} - S_n)^2 - 5 S_n^2 = 44 (-1)^n`
reduces the equation, via `X = 2 S_{n+1} - S_n` and `Z = y^2 > 0`, to
`X^2 - 5 Z^5 = 44` (n even) or `X^2 + 44 = 5 Z^5` (n odd). Lemma 2.1 records that then `X` and `Z`
are odd and `11` does not divide `X Z`.

`main` states exactly this reduction: for positive `n, y` with `F_{n+5} + F_n = y^5`, with `X, Z`
as above, `Z > 0`, the correct one of the two quintic equations holds, and `X`, `Z` are odd with
`11 ∤ X Z`. NOT covered: the paper's main theorem that the equation has no solutions at all (it
needs ideal factorization in `Q(√11)`, `Q(√-11)` and computer-solved Thue equations).
-/

namespace OMA.S_arxiv_2611_19995

theorem main : ∀ n y : ℕ, 0 < n → 0 < y → Nat.fib (n + 5) + Nat.fib n = y ^ 5 →
    ∀ X Z : ℤ,
      X = 2 * ((Nat.fib (n + 6) : ℤ) + Nat.fib (n + 1)) - ((Nat.fib (n + 5) : ℤ) + Nat.fib n) →
      Z = (y : ℤ) ^ 2 →
      0 < Z ∧ (Even n → X ^ 2 - 5 * Z ^ 5 = 44) ∧ (Odd n → X ^ 2 + 44 = 5 * Z ^ 5) ∧
        Odd X ∧ Odd Z ∧ ¬ ((11 : ℤ) ∣ X * Z) := by
  sorry

end OMA.S_arxiv_2611_19995
