import Mathlib

/-!
# A354793: Hamming weight of A354783(n)
Source: https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A354/A354793.seq

Michel Dekking's conjecture of July 23, 2022 gives the twelve terms starting
at each n > 28 with n congruent to 5 modulo 12. The exceptional word occurs
exactly at the indices in A354789.

Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and
Walter Trump, The Binary Two-Up Sequence, arXiv:2209.04108v1 (2022),
Theorem 4.1 and Tables 11, 16, and 17, prove the atom structure of A354169.
The window-sum and complemented Hamming weight result is derived from that
structure. See https://arxiv.org/abs/2209.04108.
-/

namespace OMA.S_oeis_a354793

/-- The greedy binary two-up sequence (A354169, offset 0).
At index n the final floor(n/2) prior terms must be disjoint from the new term. -/
noncomputable def binaryTwoUp (n : ℕ) : ℕ :=
  sInf {m : ℕ | (∀ i : Fin n, m ≠ binaryTwoUp i.val) ∧
    (∀ i : Fin n, (n + 1) / 2 ≤ i.val → m &&& binaryTwoUp i.val = 0)}
termination_by n
decreasing_by all_goals exact i.isLt

/-- A354757, the sum over all indices from ceil(n/2) through n-1. -/
noncomputable def windowSum (n : ℕ) : ℕ :=
  (Finset.Ico ((n + 1) / 2) n).sum binaryTwoUp

/-- Drop the leading 1 and complement the remaining digits of m.
The formula also gives 0 at m = 0. -/
def complementTail (m : ℕ) : ℕ :=
  2 ^ m.log2 - 1 - (m - 2 ^ m.log2)

/-- A354793, with its OEIS indexing starting at 1. -/
noncomputable def weight (n : ℕ) : ℕ :=
  (complementTail (windowSum n)).bitIndices.length

/-- A354789, with index starting at 0. -/
def exceptionIndex (k : ℕ) : ℕ :=
  if k % 2 = 0 then 9 * 2 ^ (k / 2) - 7 else 3 * 2 ^ (k / 2 + 2) - 7

noncomputable def wordAt (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin 12 => weight (n + i.val))

theorem main : ∀ n : ℕ, 28 < n → n % 12 = 5 →
    (n ∈ Set.range exceptionIndex → wordAt n = [3,1,3,1,2,0,1,1,2,0,2,2]) ∧
    (n ∉ Set.range exceptionIndex → wordAt n = [3,1,2,0,1,1,3,1,2,0,2,2]) := by
  sorry

end OMA.S_oeis_a354793
