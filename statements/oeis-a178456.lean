import Mathlib

/-!
# A178456: Primes p such that p-1 or p+1 has more than two distinct prime divisors.

Source: https://oeis.org/A178456
Credit: @chikchikchak

The entry (Vladimir Shevelev, Dec 23 2010) writes A(x), t(x), T(x) for the counting functions of this
sequence, of the twin primes in this sequence and of all twin primes, and states two conjectures:
(1) assuming there are infinitely many twin primes, t(x) ~ T(x) as x tends to infinity, and
(2) for x >= 31, t(x)/A(x) > T(x)/pi(x).

Conventions (the entry speaks of pairs of twin primes in this sequence; as in statements/oeis-a178527.lean,
the companion entry for the pairs (p, p + 4)): a twin pair (p, p + 2) is counted by T(x) once both primes are
at most x, and by t(x) when moreover both primes belong to this sequence. The counting functions are positive
for x >= 31 (29 and 31 are in the sequence), so (2) is stated with the denominators cleared, and t(x) ~ T(x)
is stated as t(x)/T(x) tending to 1.
-/

namespace OMA.S_oeis_a178456

open Finset Filter Topology

/-- Membership in A178456: a prime `p` such that `p - 1` or `p + 1` has more than two distinct
prime divisors. -/
def inSequence (p : ℕ) : Prop :=
  p.Prime ∧ (2 < (p - 1).primeFactors.card ∨ 2 < (p + 1).primeFactors.card)

instance (p : ℕ) : Decidable (inSequence p) := by
  unfold inSequence
  infer_instance

/-- The number of `n ≤ x` with property `P`. -/
def count (P : ℕ → Prop) [DecidablePred P] (x : ℕ) : ℕ :=
  ((range (x + 1)).filter P).card

/-- `p` is the smaller prime of a twin prime pair `(p, p + 2)`. -/
def twinPair (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

instance (p : ℕ) : Decidable (twinPair p) := by
  unfold twinPair
  infer_instance

/-- `p` is the smaller prime of a twin prime pair both of whose primes belong to this sequence. -/
def sequenceTwinPair (p : ℕ) : Prop := inSequence p ∧ inSequence (p + 2)

instance (p : ℕ) : Decidable (sequenceTwinPair p) := by
  unfold sequenceTwinPair
  infer_instance

/-- Both conjectures of the entry: (1) if there are infinitely many twin primes then t(x) ~ T(x), and
(2) t(x)/A(x) > T(x)/pi(x) for every x >= 31, where A(x) = count inSequence x,
t(x) = count sequenceTwinPair (x - 2), T(x) = count twinPair (x - 2) and pi(x) = count Nat.Prime x. -/
theorem main :
    ((∀ N : ℕ, ∃ p : ℕ, N < p ∧ twinPair p) →
      Tendsto (fun x : ℕ => (count sequenceTwinPair (x - 2) : ℝ) / count twinPair (x - 2))
        atTop (𝓝 1)) ∧
    ∀ x : ℕ, 31 ≤ x →
      count twinPair (x - 2) * count inSequence x <
        count sequenceTwinPair (x - 2) * count Nat.Prime x := by
  sorry

end OMA.S_oeis_a178456
