import Mathlib

/-!
# Long arithmetic progressions in the primes

Source: https://oeis.org/A210505
Credit: @stoyanov-x

OEIS A210505 records the numbers `k` for which
`2*k+7, 4*k+7, ..., 12*k+7` are all prime. Its source conjectures the natural
generalization: for every odd prime `p`, infinitely many `k` make all
`2*j*k+p` prime for `1 <= j < p`.
-/

namespace OMA.S_oeis_a210505

/-- The prime-progression condition for a fixed odd prime `p` and step `k`. -/
def allProgressionsPrime (p k : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 (p - 1), (2 * j * k + p).Prime

/-- **OEIS A210505 conjecture.** Every odd prime starts infinitely many
`p`-term arithmetic progressions in the primes with this common step. -/
theorem main :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      Set.Infinite {k : ℕ | allProgressionsPrime p k} := by
  sorry

end OMA.S_oeis_a210505
