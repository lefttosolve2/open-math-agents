import Mathlib

/-!
# A319494: Gilbreath's conjecture

Source: https://oeis.org/A319494
Credit: @Maticfu

A319494 is the triangle whose first row is the primes `2, 3, 5, 7, 11, ...` and whose every further
row consists of the absolute differences of consecutive entries of the previous one, read by
columns:

  `2; 1, 3; 1, 2, 5; 1, 0, 2, 7; 1, 2, 2, 2, 11; ...`

Gilbreath's conjecture (as recorded there) says that the first element of every row except the first
one equals `1`; equivalently the first column of the triangle is `2, 1, 1, 1, ...`. `main` states
it: for every `k ≥ 1` the `k`-th row begins with `1`.

The rows computed from this definition are exactly the entry's: `1, 2, 2, 4, 2, 4, 2, 4, ...` for
`k = 1` and first entry `1` for every `1 ≤ k ≤ 11` (computed from the first 80 primes).
-/

namespace OMA.S_oeis_a319494

/-- Row `0` of the Gilbreath triangle is the prime sequence, row `k + 1` the absolute differences
of row `k`. -/
noncomputable def gil : ℕ → ℕ → ℕ
  | 0, i => Nat.nth Nat.Prime i
  | k + 1, i => (gil k (i + 1)).dist (gil k i)

/-- A319494 (Gilbreath's conjecture): every row after the first begins with `1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → gil k 0 = 1 := by
  sorry

end OMA.S_oeis_a319494
