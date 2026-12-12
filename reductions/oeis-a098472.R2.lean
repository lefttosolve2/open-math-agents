import OMAStatements.S_oeis_a098472

/-!
Use the common residue of the three Mersenne exponents modulo 96. A finite
covering proves compositeness in 94 classes of the shift exponent, leaving
only the residues 1 and 65 modulo 96.
-/

namespace OMA.R_oeis_a098472_R2

open OMA.S_oeis_a098472

/-- The common covering of the nonexceptional residues. -/
def H1 : Prop :=
  ∀ p k : ℕ, 127 ≤ p → p % 96 = 31 → k % 96 ≠ 1 → k % 96 ≠ 65 →
    ¬ Nat.Prime ((2 ^ p - 1) * 2 ^ k - 1)

/-- Identification of the three Mersenne primes in the statement. -/
def H2 : Prop :=
  mersennePrime 12 = 2 ^ 127 - 1 ∧ mersennePrime 14 = 2 ^ 607 - 1 ∧
    mersennePrime 15 = 2 ^ 1279 - 1

/-- Compositeness in the two classes left by the covering. -/
def H3 : Prop :=
  ∀ p ∈ ({127, 607, 1279} : Finset ℕ), ∀ k : ℕ, k % 96 = 1 ∨ k % 96 = 65 →
    ¬ Nat.Prime ((2 ^ p - 1) * 2 ^ k - 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a098472.main := by
  intro covered ⟨h12, h14, h15⟩ remaining k _
  rw [h12, h14, h15]
  have h (p : ℕ) (hp : p ∈ ({127, 607, 1279} : Finset ℕ))
      (hp₁ : 127 ≤ p) (hp₂ : p % 96 = 31) : ¬ Nat.Prime ((2 ^ p - 1) * 2 ^ k - 1) := by
    by_cases h : k % 96 = 1 ∨ k % 96 = 65
    · exact remaining p hp k h
    · exact covered p k hp₁ hp₂ (fun e ↦ h (Or.inl e)) (fun e ↦ h (Or.inr e))
  exact ⟨h 127 (by decide) (by decide) (by decide), h 607 (by decide) (by decide) (by decide),
    h 1279 (by decide) (by decide) (by decide)⟩

end OMA.R_oeis_a098472_R2
