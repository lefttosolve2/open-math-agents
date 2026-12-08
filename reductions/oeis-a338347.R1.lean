import OMAStatements.S_oeis_a338347

-- Reduction oeis-a338347.R1 of A338347: a(n) = index k such that A338338(k) = n, or -1 if n does not appear in A338338.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A338347: surjectivity of the greedy A338338 sequence

The target is the surjectivity of the lexicographically earliest valid sequence `s`
(every prime's runs of consecutive multiples have length exactly `3`): every positive
integer appears. This mirrors the merged split of the sister root `oeis-a338338.R1`,
transported to the `0`-based `IsValid` / `IsLexEarliest` phrasing of A338347.

Local admissibility of a positive value `v` at position `n` (after the prefix
`s 0, …, s (n-1)`): `v` is divisible by every prime whose run of multiples ending at
`n - 1` has length `1` or `2` (such a run must continue to length `3`), and by no prime
whose run ending at `n - 1` already has length `3` (such a run must stop).

* `H1` (provable, the greedy rule): the lexicographically earliest valid sequence satisfies
  `s n ≤ v` for every positive, previously unused, locally admissible `v`. Proof idea (as in
  `oeis-a338338.R1`): extend the length-`n` prefix by `v` and then by blocks built from fresh
  primes above every value used so far, giving a valid sequence that agrees with `s` below `n`;
  lexicographic minimality then forces `s n ≤ v`.
* `H2` (open core): every valid sequence obeying the greedy rule is onto the positive integers.
  The greedy rule and validity pin the sequence term by term, so this is the surjectivity of the
  concrete greedy sequence (its terms match the OEIS data, simulated to `n = 10 ^ 5`).

`main`: `H1` supplies the greedy rule for the lex-earliest `s`, and `H2` turns it into
surjectivity, which is exactly the target.
-/

namespace OMA.R_oeis_a338347_R1

open OMA.S_oeis_a338347

/-- The greedy rule holds for every lexicographically earliest valid sequence. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s →
    ∀ n v, 0 < v → (∀ i, i < n → s i ≠ v) →
      (∀ p : ℕ, p.Prime → 1 ≤ n → p ∣ s (n - 1) →
        ¬ (3 ≤ n ∧ p ∣ s (n - 2) ∧ p ∣ s (n - 3)) → p ∣ v) →
      (∀ p : ℕ, p.Prime → 3 ≤ n → p ∣ s (n - 1) → p ∣ s (n - 2) → p ∣ s (n - 3) → ¬ p ∣ v) →
      s n ≤ v

/-- Every valid sequence obeying the greedy rule takes every positive value. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsValid s →
    (∀ n v, 0 < v → (∀ i, i < n → s i ≠ v) →
      (∀ p : ℕ, p.Prime → 1 ≤ n → p ∣ s (n - 1) →
        ¬ (3 ≤ n ∧ p ∣ s (n - 2) ∧ p ∣ s (n - 3)) → p ∣ v) →
      (∀ p : ℕ, p.Prime → 3 ≤ n → p ∣ s (n - 1) → p ∣ s (n - 2) → p ∣ s (n - 3) → ¬ p ∣ v) →
      s n ≤ v) →
    ∀ m : ℕ, 0 < m → ∃ i, s i = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338347.main := by
  intro h1 h2 s hs m hm
  exact h2 s hs.1 (h1 s hs) m hm

end OMA.R_oeis_a338347_R1
