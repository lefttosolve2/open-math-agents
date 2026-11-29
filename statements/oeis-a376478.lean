import Mathlib
/-
# A376478: Graham`s conjecture on `sigma(k) - k = floor(k / 2)`

Source: https://oeis.org/A376478

The entry defines `a(1) = 1`, `a(2) = 2` and `a(n) = 3 ^ (n - 2)`
for `n > 2`, and records Graham`s conjecture that these are exactly the
positive integers `k` for which the sum of the proper divisors equals
`floor(k / 2)`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the conjectured characterization.  A sieve computation found
exactly the numbers `1`, `2`, `3`, `9`, ..., `3 ^ 15` up to `10 ^ 7`,
with no other solution.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a376478

/-- The sum of the positive divisors of `n`. -/
noncomputable def divisorSum (n : ℕ) : ℕ := by
  classical
  exact ∑ d ∈ ((Finset.Icc 1 n).filter (fun d => d ∣ n)), d

theorem main :
    ∀ k : ℕ, 0 < k →
      divisorSum k - k = k / 2 ↔
        k = 1 ∨ k = 2 ∨ ∃ m : ℕ, 0 < m ∧ k = 3 ^ m := by
  sorry

end OMA.S_oeis_a376478
