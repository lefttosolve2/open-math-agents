import OMAReductions.R_oeis_a372707_R1

namespace OMA.R_oeis_a372707_R1_H2_R1

/-- This family supplies arbitrarily large witnesses outside the old even families. -/
def H1 : Prop :=
  (∀ m : ℕ, (∃ p : ℕ, p.Prime ∧ 228 < p ∧ p % 1430 = 773 ∧ m = 2 * p + 2048) →
    (∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m) ∧
    (∀ k : ℕ, m ≠ 2 ^ k) ∧
    (¬ ∃ p : ℕ, p.Prime ∧ p % 20 = 3 ∧ 23 ≤ p ∧ m = 2 * p + 32)) ∧
  (∀ N : ℕ, ∃ m : ℕ, N < m ∧ (∃ p : ℕ, p.Prime ∧ 228 < p ∧ p % 1430 = 773 ∧ m = 2 * p + 2048))

/-- Remaining positive even values outside all proved families. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 2 = 0 → 0 < m → (∀ k : ℕ, m ≠ 2 ^ k) →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 20 = 3 ∧ 23 ≤ p ∧ m = 2 * p + 32) →
    ¬ (∃ p : ℕ, p.Prime ∧ 228 < p ∧ p % 1430 = 773 ∧ m = 2 * p + 2048) → ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m

theorem main : H1 → H2 → OMA.R_oeis_a372707_R1.H2 := by
  intro hfamily rest m hm hp hpow hold
  by_cases h : (∃ p : ℕ, p.Prime ∧ 228 < p ∧ p % 1430 = 773 ∧ m = 2 * p + 2048)
  · exact (hfamily.1 m h).1
  · exact rest m hm hp hpow hold h

end OMA.R_oeis_a372707_R1_H2_R1
