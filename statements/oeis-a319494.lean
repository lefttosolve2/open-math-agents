import Mathlib

/-!
# A319494: Triangle of the consecutive absolute differences between consecutive elements of the previous row, first row being the prime numbers (A000040), read by columns.

Source: https://oeis.org/A319494
Credit: @moopmopper

Comment in the entry (Rémy Sigrist, Nov 15 2018): Gilbreath's conjecture says that the first
element of each row except the first row equals 1.

Conventions:
* Rows are numbered from `0`. `T k j` is the element number `j` (counting from `j = 0`) of row
  `k`. Row `0`, the entry's first row, is the sequence of primes: `T 0 j = Nat.nth Nat.Prime j`,
  so `T 0 0 = 2`, `T 0 1 = 3`, `T 0 2 = 5`, ...
* Row `k + 1` lists the absolute differences of consecutive elements of row `k`:
  `T (k + 1) j = |T k (j + 1) - T k j|`, written with `Nat.dist` (all entries are natural
  numbers).
* "The first element of each row except the first row" is `T k 0` for every `k ≥ 1`.
* The entry lists the triangle read by columns (column `c` holds the `T k j` with
  `2 * j + k = c`, top to bottom); the reading order plays no role in the statement.
* Sanity check: a direct computation of `T` reproduces the entry's 72 listed terms in this
  reading order, and gives `T k 0 = 1` for all `1 ≤ k < 3000`.
-/

namespace OMA.S_oeis_a319494

/-- The difference triangle: row `0` is the primes `2, 3, 5, 7, 11, ...`, and row `k + 1` lists
the absolute differences of consecutive elements of row `k`. -/
noncomputable def T : ℕ → ℕ → ℕ
  | 0, j => Nat.nth Nat.Prime j
  | k + 1, j => Nat.dist (T k (j + 1)) (T k j)

/-- Gilbreath's conjecture: the first element of every row after the first equals `1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → T k 0 = 1 := by
  sorry

end OMA.S_oeis_a319494
