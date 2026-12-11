import OMAReductions.R_oeis_a106575_R1
import Mathlib
namespace OMA.R_oeis_a106575_R1_H1_R1
def H1 : Prop := ∀ m : ℕ, m ≤ 150 → 0 < m →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 * m) ^ 2
def H2 : Prop := ∀ m : ℕ, m ≤ 150 → 0 < m →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ q + (2 * m) ^ 2 = p
theorem main : H1 → H2 → OMA.R_oeis_a106575_R1.H1 := by
  intro h1 h2 m h150 hm
  exact ⟨h1 m h150 hm, h2 m h150 hm⟩
end OMA.R_oeis_a106575_R1_H1_R1
