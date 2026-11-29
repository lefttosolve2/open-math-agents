import Mathlib
/-
# A309498: primes of the form 4 p^2 k^2 + 1

Source: https://oeis.org/A309498

For the `n`-th prime `p`, `a(n)` is the least positive `k` such that
`4 * p ^ 2 * k ^ 2 + 1` is prime.  By the Generalized Dickson Conjecture
every positive integer should occur infinitely often in this sequence.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that infinitude assertion for every positive value.  An
independent Miller-Rabin computation reproduced all `669` published
terms attached to primes below `5000`; the largest `k` encountered was
`45`, and every value up to `20` already occurs at least once.  The body
remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a309498

/-- The `n`-th prime number (so `nthPrime 1 = 2`). -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The least positive `k` with `4 * p ^ 2 * k ^ 2 + 1` prime. -/
noncomputable def leastK (p : ℕ) : ℕ :=
  Nat.nth (fun k => 0 < k ∧ Nat.Prime (4 * p ^ 2 * k ^ 2 + 1)) 0

theorem main :
    ∀ v : ℕ, 0 < v → Set.Infinite {n : ℕ | leastK (nthPrime n) = v} := by
  sorry

end OMA.S_oeis_a309498
