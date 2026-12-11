import OMAReductions.R_mo_234468_R1
import Mathlib
namespace OMA.R_mo_234468_R1_H3_R1

open OMA.S_mo_234468
def H1 : Prop := ∀ i : ℕ, 2 ≤ i → ∃ n : ℕ, IsLeast {m : ℕ | candidate i m} n
def H2 : Prop := ∀ i : ℕ, 2 ≤ i →
    (∀ n : ℕ, IsLeast {m : ℕ | admissible i m} n ↔ IsLeast {m : ℕ | candidate i m} n)
theorem main : H1 → H2 → OMA.R_mo_234468_R1.H3 := by
  intro h1 h2 i h2i
  exact ⟨h1 i h2i, h2 i h2i⟩
end OMA.R_mo_234468_R1_H3_R1
