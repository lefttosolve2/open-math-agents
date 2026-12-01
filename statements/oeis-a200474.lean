import Mathlib

/-!
# A200474: Cramér's conjecture on prime gaps

Source: https://oeis.org/A200474
Credit: @Maticfu

`A200474 n = ⌊10 (p_{n+1} - p_n) / (log p_n)^2⌋`, where `p_n` is the `n`-th prime; its data begin
`3, 6, 2, 4, 6, 1, 5, 3, 1, 2, ...` with offset `n = 5` (e.g. `a(9) = 6` because
`10·(29 - 23)/(log 23)^2 = 6.1029…`).

The entry records that Cramér's conjecture (the gap `p_{n+1} - p_n` is `O((log p_n)^2)`) holds in the
sharp form: it is true if `a(n) < 10` for every `n ≥ 5`, i.e. if `p_{n+1} - p_n < (log p_n)^2` for
every `n ≥ 5`. `main` states exactly that inequality. The entry also notes that Cramér implies
Andrica's conjecture (`√p_{n+1} - √p_n < 1`).

The rendering was checked against the data: the formula reproduces the entry's terms at offset `5`,
and the inequality `p_{n+1} - p_n < (log p_n)^2` was verified for all primes below `3·10^6`
(the largest ratio `(p_{n+1} - p_n)/(log p_n)^2` in that range is `0.7026`, at `p = 2010733`).
-/

namespace OMA.S_oeis_a200474

/-- A200474: Cramér's conjecture, in the form recorded there — `p_{n+1} - p_n < (log p_n)^2` for
every `n ≥ 5`, where `p_n` is the `n`-th prime. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    ((Nat.nth Nat.Prime n : ℝ) - (Nat.nth Nat.Prime (n - 1) : ℝ)) <
      (Real.log (Nat.nth Nat.Prime (n - 1)) : ℝ) ^ 2 := by
  sorry

end OMA.S_oeis_a200474
