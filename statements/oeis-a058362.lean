import Mathlib

/-!
# OEIS A058362: initial primes of sets of 6 consecutive primes in arithmetic progression

Source: https://oeis.org/A058362
Credit: @trnorga

A058362 lists the primes `p` such that six consecutive primes form an arithmetic progression
with positive difference starting at `p`; the first term is `121174811`, and the six primes are
`121174811 + 30*k` for `0 <= k < 6`. (Checked out of band here: each of these six numbers is
prime and no number strictly between two consecutive ones is, so they really are consecutive
primes, with common difference `30`.)

The entry states the general conjecture: `It is conjectured that there exist arbitrarily long
sequences of consecutive primes in arithmetic progression.` That is `main`: for every length
`k >= 1` there is a starting index `s` and a positive difference `d` such that the `k`
consecutive primes `p_s, p_(s+1), ..., p_(s+k-1)` form an arithmetic progression with
difference `d`, where `p_i = Nat.nth Nat.Prime i` (`p_0 = 2`, `p_1 = 3`, ...).

The prime progression is required to be consecutive in the sequence of all primes, which is
stronger than asking only for arbitrarily long arithmetic progressions of primes.
-/

namespace OMA.S_oeis_a058362

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      ∃ s d : ℕ, 0 < d ∧
        ∀ i : ℕ, i < k → Nat.nth Nat.Prime (s + i) = Nat.nth Nat.Prime s + i * d := by
  sorry

end OMA.S_oeis_a058362
