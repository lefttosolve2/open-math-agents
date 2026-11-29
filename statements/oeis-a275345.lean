import Mathlib

/-!
# A275345: Recovering the prime signature from a matrix spectral radius

Source: https://oeis.org/A275345
The conjecture and its linked computation compare both directions of the
correspondence between spectral radii and prime signatures.
-/

namespace OMA.S_oeis_a275345

/-- The divisibility matrix, with its top-right and bottom-right entries swapped.
For size one the two entries coincide. -/
def modifiedDivisibility (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if j.val + 1 = n then
    if i.val = 0 then 1 else 0
  else if j.val + 1 ∣ i.val + 1 then 1 else 0

noncomputable def spectralRadius (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ z : ℂ, (modifiedDivisibility n).charpoly.eval z = 0 ∧ r = ‖z‖}

/-- The multiset of positive exponents in the prime factorization. -/
def signature (n : ℕ) : Multiset ℕ := n.primeFactors.val.map (n.factorization ·)

/-- Two positive sizes have equal spectral radii exactly when their prime
signatures agree. -/
theorem main :
    ∀ m n : ℕ, 0 < m → 0 < n →
      spectralRadius m = spectralRadius n ↔ signature m = signature n := by
  sorry

end OMA.S_oeis_a275345
