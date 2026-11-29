import Mathlib

/-!
# A391072: divergence of the number of surviving twin-prime candidates

Source: https://oeis.org/A391072, Leif Nordqvist, November 27, 2025.
Credit: @rgoldman73-dev (Codex).

This is the first conjecture in the entry: a(n) tends to infinity.
The sequence is defined by the explicit formula printed in its FORMULA
section, also used in both supplied programs. The n-th prime is
Nat.nth Nat.Prime (n-1), since Mathlib numbers primes starting at zero.
The entry gives a(1)=0 and a(2)=2; a(0)=0 is an irrelevant extension.

This statement concerns the count before sieving by the n-th prime.
The separate conjecture identifying the count after that additional
sieve with A059861 is not part of this target.
-/

namespace OMA.S_oeis_a391072

noncomputable def a (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then 2 else
    Nat.nth Nat.Prime (n - 1) *
      ∏ i ∈ Finset.Icc 2 (n - 1), (Nat.nth Nat.Prime (i - 1) - 2)

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a391072
