import Mathlib

/-!
# A226617: primitive cycles of the Collatz-like 3x+k function

Source: https://oeis.org/A226617
Credit: @Maticfu

For an odd `k`, the Collatz-like `3x+k` function is

  `T_k x = x/2` if `x` is even, `(3x+k)/2` if `x` is odd.

`A226617 n` is the smallest positive `k`, or `0` if there is none, whose `T_k` has a cycle of
positive integers containing `1` and exactly `n` odd elements. Its data begin
`1, 11, 43, 55, 643, 97, 673, 41, ...`, witnessed by the cycles

  `k = 1:   {1, 2}` (1 odd element),
  `k = 11:  {1, 7, 16, 8, 4, 2}` (2),
  `k = 43:  {1, 23, 56, 28, 14, 7, 32, 16, 8, 4, 2}` (3),
  `k = 55:  {1, 29, 71, 134, 67, 128, 64, 32, 16, 8, 4, 2}` (4),
  `k = 643: {1, 323, 806, 403, 926, 463, 1016, 508, 254, 127, 512, 256, 128, 64, 32, 16, 8, 4, 2}` (5).

The entry's conjecture is that `A226617 n > 0` for all `n`, i.e. that the number of odd elements of
such cycles is unbounded; `main` states this without introducing the least such `k`: for every `n`
there are `k`, `x` and `m` giving a genuine `m`-cycle of `T_k` that contains `1` and has exactly `n`
odd elements. Note that `k = 0` is a `T_0` fixed point at every `x`, so the condition `gcd(k,6)=1`
recorded in the entry for primitive cycles is what makes the claim nontrivial; a cycle of length
`m` is asked to have its `m` elements pairwise distinct.
-/

namespace OMA.S_oeis_a226617

/-- The Collatz-like `3x+k` function, `x/2` for even `x` and `(3x+k)/2` for odd `x`. -/
def T (k x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + k) / 2

/-- The number of odd elements of the `m`-cycle of `T_k` through `x`. -/
def oddCount (k x m : ℕ) : ℕ := ((Finset.range m).filter (fun i => (T k)^[i] x % 2 = 1)).card

/-- A226617: the odd-element counts of cycles of the `3x+k` functions containing `1` are unbounded,
i.e. `A226617 n > 0` for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k x m : ℕ,
    Nat.Coprime k 6 ∧ 0 < m ∧ (T k)^[m] x = x ∧
    (∃ i, i < m ∧ (T k)^[i] x = 1) ∧
    (∀ i j, i < m → j < m → (T k)^[i] x = (T k)^[j] x → i = j) ∧
    oddCount k x m = n := by
  sorry

end OMA.S_oeis_a226617
