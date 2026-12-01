import Mathlib

/-!
# A362465: signed sums of consecutive primes

Source: https://oeis.org/A362465
Credit: @Maticfu

`A362465 n` is the least number `k ≥ 2` of consecutive primes, taken with signs `±1`, whose signed
sum equals `n`; its data begin `3, 2, 2, 4, 2, 2, 2, 3, 2, 3, 2, 3, ...` (indices from `0`), e.g.
`a(1) = 2` because `-2 + 3 = 1`, `a(3) = 4` because `2 + 3 + 5 - 7 = 3`, and `a(29) = 5` because
`3 - 5 + 7 + 11 + 13 = 29`.

The sequence is inspired by a conjecture of Carlos Rivera (2000), relaxed in this entry by dropping
Rivera's requirement that the primes be smaller than `n`: every positive integer is such a signed
sum. The entry notes that this differs from Polignac's conjecture only in the even case (an even
number of consecutive odd signed primes has even sum), and that the terms are computed under the
Baker–Harman–Pintz bound `p_{k+1} - p_k ≪ p_k^{0.525}`.

`main` states that for every `n ≥ 1` such a signed sum exists, in the form that introduces no least
`k`: some `k ≥ 2` consecutive primes, starting anywhere, carry signs `±1` summing to `n`.

The rendering was checked against the data: the least `k` computed by brute force for `n < 30`
reproduces the entry's terms exactly, including `a(3) = 4` and `a(29) = 5`.
-/

namespace OMA.S_oeis_a362465

/-- The signed sum of the `k` consecutive primes starting at the `(m+1)`-st prime, with sign
`ε j` on the `j`-th of them. -/
noncomputable def ssum (k m : ℕ) (ε : Fin k → ℤ) : ℤ := ∑ j : Fin k, ε j * ((Nat.nth Nat.Prime (m + j) : ℕ) : ℤ)

/-- A362465: every positive integer is a signed sum of `k ≥ 2` consecutive primes (Rivera's
conjecture, as relaxed in the entry). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, 2 ≤ k ∧ ∃ ε : Fin k → ℤ,
    (∀ j, ε j = 1 ∨ ε j = -1) ∧ ssum k m ε = n := by
  sorry

end OMA.S_oeis_a362465
