import Mathlib

/-!
# A217472: Coefficient table for polynomials used for the formula of partial sums of odd powers of even-indexed Fibonacci numbers.

Source: https://oeis.org/A217472
Credit: @bufoproover

A217472 refers to A217475 for Melham's conjecture. The multiplier `pL(m)`
is the product `L(1) L(3) ⋯ L(2m+1)`, as in the conjecture stated by
Sun, Xie, and Yang, rather than the sum printed in A217475. ([oeis.org](https://oeis.org/A217472))

For every integer `m ≥ 1`, there is a polynomial `P` with integer
coefficients and degree exactly `2m − 1` such that, for every integer
`n ≥ 0`, multiplying the sum of `F(2k)^(2m+1)` over `k = 0, …, n`
by `pL(m)` gives `(F(2n+1) − 1)^2 P(F(2n+1))`. The same polynomial
must work for all `n`. The sum includes both endpoints, as in A217472.

The Fibonacci and Lucas sequences are indexed from zero. Both satisfy
the recurrence `a(r+2) = a(r+1) + a(r)` for `r ≥ 0`, with
`F(0) = 0`, `F(1) = 1`, `L(0) = 2`, and `L(1) = 1`. ([arxiv.org](https://arxiv.org/html/1502.03294v1))
-/

namespace OMA.S_oeis_a217472

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      ∃ P : Polynomial ℤ, P.natDegree = 2 * m - 1 ∧
        ∀ n : ℕ,
          let x : ℤ := Nat.fib (2 * n + 1)
          (Finset.prod (Finset.range (m + 1)) (fun j => (lucas (2 * j + 1) : ℤ))) *
            (Finset.sum (Finset.range (n + 1))
              (fun k => (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1))) =
            (x - 1) ^ 2 * P.eval x := by
  sorry

end OMA.S_oeis_a217472
