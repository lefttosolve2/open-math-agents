import Mathlib

/-!
# Gaps between successive twin-prime pairs

Source: https://oeis.org/A053319
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

OEIS A001359 lists the smaller member `p` of each twin-prime pair
`(p, p + 2)`.  OEIS A014574 lists the corresponding averages `p + 1`.
OEIS A053319 is the sequence of differences between the smaller members of
successive pairs:

  `a(n) = A001359(n + 1) - A001359(n)`.

The conjecture recorded at A053319 is that, for `n > 2`,

  `a(n) < log(A014574(n))^3`,

where `log` is the natural logarithm.
-/

namespace OMA.S_oeis_a053319

/-- The smaller member of the `n`th twin-prime pair, with `n` one-based. -/
noncomputable def twinLower (n : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ (p + 2).Prime) (n - 1)

/-- The gap between successive smaller members of twin-prime pairs. -/
noncomputable def a (n : ℕ) : ℕ :=
  twinLower (n + 1) - twinLower n

/-- A053319: the successive-gap conjecture for twin primes. -/
theorem main :
    ∀ n : ℕ, 2 < n →
      (a n : ℝ) < (Real.log ((twinLower n + 1 : ℕ) : ℝ)) ^ 3 := by
  sorry

end OMA.S_oeis_a053319
