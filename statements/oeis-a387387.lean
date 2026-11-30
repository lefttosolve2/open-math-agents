import Mathlib

namespace OMA.S_oeis_a387387

/-- A finite set of offsets is admissible when every prime modulus allows a
translate that has no term divisible by that prime. -/
def admissible (s : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ h ∈ s, ¬ q ∣ a + h

/-- The existential form of the prime k-tuple conjecture. -/
def primeTuples : Prop :=
  ∀ s : Finset ℕ, admissible s → ∀ B : ℕ, ∃ a : ℕ, B < a ∧
    ∀ h ∈ s, (a + h).Prime

/-- Each admissible composition in A387383 corresponds to its set of
cumulative sums, starting from zero. A387387 is nonzero precisely when
this set is realized with no intervening primes. -/
theorem main : primeTuples → ∀ s : Finset ℕ, 0 ∈ s → admissible s →
    ∃ a : ℕ, ∀ d : ℕ, d ≤ s.sup id → ((a + d).Prime ↔ d ∈ s) := by
  sorry

end OMA.S_oeis_a387387
