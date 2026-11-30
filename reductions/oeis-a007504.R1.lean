import OMAStatements.S_oeis_a007504

-- Reduction oeis-a007504.R1 of A007504: Sum of the first n primes.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the three A007504 conjectures at their verified bounds

Zhi-Wei Sun's conjectures in https://oeis.org/A007504, as formalized in
`statements/oeis-a007504.lean`, are the conjunction of three representation claims:

1. every `n >= 5340` is `a i + a j + 2 * a k` for positive `i, j, k`;
2. every `n > 16866` is `p + a k` with `p` prime and `k` positive;
3. every `n > 13392` is `q + a k` with `q` practical and `k` positive,

where `a n` is the sum of the first `n` primes. The OEIS entry records a finite verified
range for each claim:

* claim 1 "has been verified for `n <= 10^5`";
* claims 2 and 3 "have been verified for `n <= 2 * 10^7`"
  (Zhi-Wei Sun, comments of Oct 09 and Oct 15 2025).

This reduction cuts every claim exactly at its verified bound: `H2` and `H4` are the three
open tails and `H1` and `H3` are the finite verified ranges (the ranges of claims 2 and 3
share the bound `2 * 10^7`, so they form the two components of `H3`). `main` performs the
three case distinctions; no claim of the target is assumed beyond its own statement cut at
the verified bounds, and the finite range is strictly smaller than the target in each case.
-/

namespace OMA.R_oeis_a007504_R1

open OMA.S_oeis_a007504

/-- Verified range of claim 1: every `n` from `5340` to `10 ^ 5` is
`a i + a j + 2 * a k` for positive `i, j, k`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5340 ≤ n → n ≤ 100000 →
    ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ n = a i + a j + 2 * a k

/-- Open tail of claim 1: every `n > 10 ^ 5` is `a i + a j + 2 * a k` for positive
`i, j, k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000 < n →
    ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ n = a i + a j + 2 * a k

/-- Verified ranges of claims 2 and 3, which share the bound `2 * 10 ^ 7`: every
`n` from `16867` to `2 * 10 ^ 7` is `p + a k` with `p` prime, and every `n` from
`13393` to `2 * 10 ^ 7` is `q + a k` with `q` practical. -/
def H3 : Prop :=
  (∀ n : ℕ, 16866 < n → n ≤ 20000000 →
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p + a k) ∧
  (∀ n : ℕ, 13392 < n → n ≤ 20000000 →
    ∃ q k : ℕ, IsPractical q ∧ 0 < k ∧ n = q + a k)

/-- Open tails of claims 2 and 3: every `n > 2 * 10 ^ 7` is `p + a k` with `p` prime,
and every `n > 2 * 10 ^ 7` is `q + a k` with `q` practical. -/
def H4 : Prop :=
  (∀ n : ℕ, 20000000 < n → ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p + a k) ∧
  (∀ n : ℕ, 20000000 < n → ∃ q k : ℕ, IsPractical q ∧ 0 < k ∧ n = q + a k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a007504.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    by_cases h : n ≤ 100000
    · exact h1 n hn h
    · exact h2 n (by omega)
  · intro n hn
    by_cases h : n ≤ 20000000
    · exact h3.1 n hn h
    · exact h4.1 n (by omega)
  · intro n hn
    by_cases h : n ≤ 20000000
    · exact h3.2 n hn h
    · exact h4.2 n (by omega)

end OMA.R_oeis_a007504_R1
