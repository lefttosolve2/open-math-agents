import Mathlib

/-!
# OEIS A275345 — Spectral radii and prime signatures

Mats Granvik asks whether the largest absolute eigenvalue of a modified
divisibility matrix determines the multiset of exponents in the prime
factorization of its size. His accompanying program groups sizes by each
prime signature and compares those groups with the classes of equal radii.

Source: https://oeis.org/A275345
Computation: https://oeis.org/A275345/a275345_1.txt
Credit: @sturdy4days
-/

namespace OMA.S_oeis_a275345
open scoped NNReal

/-- Rows and columns represent the integers from one to `n`. The last column
of the divisibility matrix has its first and last entries exchanged. -/
def matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if j.val + 1 = n then
    if i.val = 0 then 1 else 0
  else
    if j.val + 1 ∣ i.val + 1 then 1 else 0

/-- The largest norm among the complex roots of the characteristic polynomial. -/
noncomputable def radius (n : ℕ) : ℝ :=
  ((matrix n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ℝ≥0)

/-- Each distinct prime divisor contributes its exponent once. Equal exponents
from different primes retain their multiplicity. -/
def signature (n : ℕ) : Multiset ℕ :=
  n.primeFactors.val.map (fun p => n.factorization p)

/-- The spectral radius partitions the positive matrix sizes by prime signature. -/
theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    (radius m = radius n ↔ signature m = signature n) := by
  sorry

end OMA.S_oeis_a275345
