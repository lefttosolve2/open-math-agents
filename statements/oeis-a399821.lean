import Mathlib

/-!
# A399821: maximal admissible tuples with bounded consecutive gaps

Source: https://oeis.org/A399821 (accessed 2026-12-07).
Credit: @Lengjunyi

The conjectural assertion is that infinitely many prime clusters attain the
maximum admissible cardinality, for each gap bound 2*n (including n = 0).
Finite sets encode tuples in increasing order, without repeated entries.
A cluster means a maximal set of primes joined by consecutive gaps at most 2*n;
maximality also excludes omitted primes between its endpoints.
Infinitude is expressed by clusters lying beyond every natural bound B.
This is a statement submission: only the body of main is left unproved.
-/

namespace OMA.S_oeis_a399821

/-- No prime modulus has all of its residue classes represented. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r

/-- The gap between any two successive elements is at most 2*n. -/
def BoundedGaps (n : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a < b →
    (∀ c ∈ H, ¬ (a < c ∧ c < b)) → b - a ≤ 2 * n

/-- A nonempty prime cluster, maximal under inclusion for this gap bound. -/
def PrimeCluster (n : ℕ) (H : Finset ℕ) : Prop :=
  H.Nonempty ∧ (∀ p ∈ H, p.Prime) ∧ BoundedGaps n H ∧
    ∀ K : Finset ℕ, H ⊆ K →
      (∀ p ∈ K, p.Prime) → BoundedGaps n K → K = H

theorem main :
    ∀ n : ℕ, ∃ M : ℕ,
      (∃ H : Finset ℕ, H.Nonempty ∧ Admissible H ∧
        BoundedGaps n H ∧ H.card = M) ∧
      (∀ H : Finset ℕ, H.Nonempty → Admissible H →
        BoundedGaps n H → H.card ≤ M) ∧
      ∀ B : ℕ, ∃ H : Finset ℕ,
        PrimeCluster n H ∧ H.card = M ∧ ∀ p ∈ H, B < p := by
  sorry

end OMA.S_oeis_a399821
