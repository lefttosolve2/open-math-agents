import Mathlib

/-!
# A200474: a(n) = floor(10*(prime(n+1)-prime(n))/log(prime(n))^2).

Source: https://oeis.org/A200474
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a200474

/-- The `n`th prime, with OEIS indexing `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The OEIS sequence
`floor (10 * (prime(n+1) - prime(n)) / (log (prime n))^2)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  Int.floor
    (10 * ((prime (n + 1) : ℝ) - (prime n : ℝ)) /
      (Real.log (prime n : ℝ)) ^ 2)

/-- The form of Cramér's conjecture stated in the source: for every `n >= 5`,
the displayed normalized prime gap is smaller than `10` after flooring. -/
theorem main : ∀ n : ℕ, 5 ≤ n → a n < 10 := by
  sorry

end OMA.S_oeis_a200474

