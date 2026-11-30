import Mathlib

/-!
# A135528: 1, then repeat 1,0.

Source: https://oeis.org/A135528
Credit: @derdennis123

Conjecture (comment by N. J. A. Sloane, 2023-05-08, in A135528): the Gilbreath transform of
`1, 2, 3, 5, 7, 11, 13, ...` (A008578, one followed by the primes) appears to be
`1, 1, 0, 1, 0, 1, 0, 1, ...`.

Formalization notes:
* Row `0` of the difference table is A008578, i.e. `P 0 = 1` and `P (j + 1) = Nat.nth Nat.Prime j`;
  row `k + 1` lists the absolute differences of consecutive terms of row `k`. This is the same
  recursive scheme as the already formalized Gilbreath array A036262, only with row `0` shifted by
  one (there row `0` is `2, 3, 5, 7, ...`).
* The Gilbreath transform of A008578 is the sequence of leading terms `W k 0`. The claim is
  `W 0 0 = 1` and `W k 0 = k % 2` for `k >= 1`; that is exactly A135528 read with offset 1,
  namely `1, 1, 0, 1, 0, 1, 0, ...`.
* As the OEIS comment says, this is essentially Gilbreath's conjecture. Writing `d k 0` for the
  leading terms of the difference table of the primes themselves, one has `W 0 0 = 1` and
  `W (k + 1) 0 = Nat.dist (d k 0) (W k 0)`, so `W k 0` is `1` for odd `k` and `0` for even
  `k >= 2` precisely when `d k 0 = 1` for all `k >= 1`.
-/

namespace OMA.S_oeis_a135528

/-- A008578: `1` followed by the primes, i.e. `1, 2, 3, 5, 7, 11, ...`. -/
noncomputable def P (j : ℕ) : ℕ := if j = 0 then 1 else Nat.nth Nat.Prime (j - 1)

/-- The difference table of A008578: row `0` is `P`, each next row the absolute differences of
consecutive terms of the previous one. -/
noncomputable def W : ℕ → ℕ → ℕ
  | 0, j => P j
  | k + 1, j => Nat.dist (W k (j + 1)) (W k j)

/-- The Gilbreath transform of `1, 2, 3, 5, 7, 11, ...` is `1, 1, 0, 1, 0, 1, 0, ...`, i.e. it
equals A135528 read with offset 1. -/
theorem main : W 0 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → W k 0 = k % 2 := by
  sorry

end OMA.S_oeis_a135528
