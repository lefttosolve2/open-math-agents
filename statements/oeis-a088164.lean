import Mathlib

/-!
# OEIS A088164: Meštrović's power-sum criterion for Wolstenholme primes

Source: https://oeis.org/A088164
Wolstenholme primes: primes `p` such that `binomial(2p-1, p-1) ≡ 1 (mod p^4)`; the known terms are
16843 and 2124679.
Conjecture (Romeo Meštrović, 2012, arXiv:1211.4570, Conjecture 2.10; quoted in the entry with
the letter `p`). For every integer `n ≥ 2`, `n` is a Wolstenholme prime if and only if `n^3` divides
`S_(n-2)(n)`, the sum of `j^(n-2)` over `1 ≤ j < n`. The paper proves the equivalence for primes
`p ≥ 5` and proposes it, like its other Giuga-Agoh-type conjectures, for every `n`; the
conjectural content is that the power-sum congruence fails for every composite `n`.

Conventions. `main` states the paper's form: primality is part of the left-hand side, not a
hypothesis on `n`. Both congruences are taken in `ℕ` (the second as divisibility). At `n = 2` and
`n = 3` both sides are false (`binomial(3, 1) = 3`, `binomial(5, 2) = 10`; `S_0(2) = 1`,
`S_1(3) = 3`). The two sides agree for every `n` below 6000 checked directly, and at 16843 and
2124679 (both sides true there).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a088164

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ((n.Prime ∧ (2 * n - 1).choose (n - 1) ≡ 1 [MOD n ^ 4]) ↔
        n ^ 3 ∣ ∑ j ∈ Finset.Ico 1 n, j ^ (n - 2)) := by
  sorry

end OMA.S_oeis_a088164
