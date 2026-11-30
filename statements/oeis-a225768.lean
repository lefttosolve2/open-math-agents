import Mathlib

namespace OMA.S_oeis_a225768

open Polynomial

/-- A225768 starts at zero. An empty search set has infimum zero in ℕ. -/
noncomputable def firstPrimeValue (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (k ^ 6 + n).Prime}

def Bunyakovsky : Prop :=
  ∀ f : ℤ[X], Irreducible (f.map (Int.castRingHom ℚ)) →
    0 < f.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ (p : ℤ) ∣ f.eval (x : ℤ)) →
    ∀ B : ℕ, ∃ x ≥ B, Nat.Prime (f.eval (x : ℤ)).toNat

/-- The irreducibility criterion in the entry and the conditional
existence of a positive prime-producing argument. -/
theorem main :
    (∀ n : ℕ, 1 < n → n < firstPrimeValue n →
      Irreducible (X ^ 6 + C (n : ℚ))) ∧
    (Bunyakovsky → ∀ n : ℕ, Irreducible (X ^ 6 + C (n : ℚ)) → 0 < firstPrimeValue n) := by
  sorry

end OMA.S_oeis_a225768
