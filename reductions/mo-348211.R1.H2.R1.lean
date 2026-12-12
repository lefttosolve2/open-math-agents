import OMAReductions.R_mo_348211_R1
import Mathlib

/-! Split at the least admissible p. -/

namespace OMA.R_mo_348211_R1_H2_R1

open OMA.S_mo_348211

def H1 : Prop := ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime q p → p = 2 → ∀ m ∈ {c : ℕ | ∃ A : Finset ℤ, Mediated p A ∧ (q : ℤ) ∈ A ∧ A.card = c}, ((Nat.clog 2 p + 2)) ≤ m
def H2 : Prop := ∀ p q : ℕ, 0 < q → q < p → Nat.Coprime q p → p ≠ 2 → ∀ m ∈ {c : ℕ | ∃ A : Finset ℤ, Mediated p A ∧ (q : ℤ) ∈ A ∧ A.card = c}, ((Nat.clog 2 p + 2)) ≤ m
theorem main : H1 → H2 → OMA.R_mo_348211_R1.H2 := by
  intro hA hB p q hq hqp hc
  by_cases h : p = 2
  · exact hA p q hq hqp hc h
  · exact hB p q hq hqp hc h
end OMA.R_mo_348211_R1_H2_R1
