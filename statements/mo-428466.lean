import Mathlib

/-!
# The multinomial expansion of `(1 + t + ... + t^(m-1))^n`

The question recalls the classical identity
`(1 + t + ... + t^(m-1))^n = ∑_{k_1 + ... + k_m = n} (n; k_1, ..., k_m) t^(k_2 + 2 k_3 + ... + (m-1) k_m)`
(and then asks for a `q`-analogue, i.e. a version with `q`-multinomial coefficients, which is
not formalized here).

This file formalizes the displayed classical identity itself, for all `m` and `n`, as an equality in
`ℤ[t]`: the sum runs over all `k : Fin m → ℕ` with `∑ k_i = n`
(`Finset.Nat.antidiagonalTuple m n`), `(n; k)` is the multinomial coefficient `n! / ∏ k_i!`
(`Nat.multinomial`), and index `i : Fin m` carries the exponent weight `i` (so `k_1` has weight 0,
`k_2` weight 1, etc.).

Source: https://mathoverflow.net/questions/428466
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_428466

theorem main : ∀ m n : ℕ,
    (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ i) ^ n =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m n,
        (Nat.multinomial Finset.univ k : Polynomial ℤ) *
          Polynomial.X ^ (∑ i : Fin m, (i : ℕ) * k i) := by
  sorry

end OMA.S_mo_428466
