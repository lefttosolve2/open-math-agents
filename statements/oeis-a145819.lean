import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a145819

/-- Numbers with only 0 and 1 as base-four digits. -/
inductive BinaryBaseFour : ℕ → Prop
  | zero : BinaryBaseFour 0
  | appendZero {a : ℕ} : BinaryBaseFour a → BinaryBaseFour (4 * a)
  | appendOne {a : ℕ} : BinaryBaseFour a → BinaryBaseFour (4 * a + 1)

def support (x : ℕ) : Prop :=
  (∃ a, BinaryBaseFour a ∧ x = 1 + 2 * a) ∨
    (∃ b, BinaryBaseFour b ∧ x = 1 + 4 * b)

noncomputable def withoutRepetition (x : ℕ) : ℕ := by
  classical
  exact if support x then 1 else 0

/-- The sorted union of A145812 and A145818, with an extra copy of 1. -/
noncomputable def catalogCount (x : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 x, withoutRepetition k) + if 1 ≤ x then 1 else 0

/-- A competing sequence is given by the multiplicity of each positive term. -/
def countTo (m : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 x, m k

theorem main : ∀ m : ℕ → ℕ,
    (∀ x ≥ 1, countTo m x ≤ catalogCount x) →
    (∃ x₀ : ℕ, ∀ x ≥ x₀, countTo m x < catalogCount x) →
    ∃ n : ℕ, 0 < n ∧ Even n ∧
      ¬ (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 0 < m a ∧ 0 < m b ∧ n = a + b) := by
  sorry

end OMA.S_oeis_a145819
