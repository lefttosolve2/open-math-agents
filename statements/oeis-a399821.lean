import Mathlib

/-!
# A399821: Maximum number of elements in an admissible tuple with consecutive gaps at most 2n.

Source: https://oeis.org/A399821
Credit: @minimumnz

The entry (data 1, 2, 6, 19, 41, 75, 165, 253, 391 from n = 0) comments: An admissible tuple
misses at least one residue class modulo every prime. This gives an eventual upper bound for the
number of primes in a cluster with gaps at most 2n. The Hardy-Littlewood prime-tuples conjecture
predicts infinitely many clusters attaining the bound.

The statement below is that prediction: for every `n`, there are infinitely many runs of
`a(n)` consecutive primes in which every gap between neighbouring primes is at most `2n`.
For `n = 1` (`a(1) = 2`) this is the twin prime conjecture.

Definitions: a finite set `H` of integers is admissible if for every prime `p` some residue
class modulo `p` contains no element of `H`. Its consecutive gaps are at most `g` if any two
elements `x < y` of `H` with no element of `H` strictly between them satisfy `y - x ≤ g`.
`a(n)` is the largest size of an admissible set with consecutive gaps at most `2n`; the set of
such sizes is bounded (the entry calls `a(n)` a maximum), so `sSup` is that maximum.
-/

namespace OMA.S_oeis_a399821

/-- `H` is admissible: for every prime `p`, some residue class modulo `p` misses `H`. -/
def IsAdmissible (H : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ h ∈ H, (h : ZMod p) ≠ r

/-- The gaps between consecutive elements of `H` are at most `g`. -/
def ConsecutiveGapsAtMost (H : Finset ℤ) (g : ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x < y → (∀ z ∈ H, ¬ (x < z ∧ z < y)) → y - x ≤ g

/-- `a n`: the maximum number of elements of an admissible tuple with consecutive gaps at
most `2n` (A399821). -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ H : Finset ℤ, H.card = k ∧ IsAdmissible H ∧ ConsecutiveGapsAtMost H (2 * n)}

/-- For every `n`, there are infinitely many `m` such that the `a n` consecutive primes
`p_m, p_(m+1), ..., p_(m + a n - 1)` (`Nat.nth Nat.Prime`, indexed from `0`) have all gaps
between neighbours at most `2n`: infinitely many prime clusters attain the bound. -/
theorem main : ∀ n : ℕ,
    {m : ℕ | ∀ i : ℕ, i + 1 < a n →
      Nat.nth Nat.Prime (m + i + 1) - Nat.nth Nat.Prime (m + i) ≤ 2 * n}.Infinite := by
  sorry

end OMA.S_oeis_a399821
