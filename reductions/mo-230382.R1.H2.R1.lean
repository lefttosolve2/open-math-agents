import OMAReductions.R_mo_230382_R1
import Mathlib

/-! Split at the least admissible N. -/

namespace OMA.R_mo_230382_R1_H2_R1

open OMA.S_mo_230382

def H1 : Prop := ∀ N r : ℕ, 5000 ≤ N → 1 ≤ r → r ≤ N → N = 5000 → ∀ m ∈ {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = N ∧ j ≤ r ∧ x = m₀.choose j * m₁.choose (r - j)}, m ≤ (((N - 1).choose r))
def H2 : Prop := ∀ N r : ℕ, 5000 ≤ N → 1 ≤ r → r ≤ N → N ≠ 5000 → ∀ m ∈ {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = N ∧ j ≤ r ∧ x = m₀.choose j * m₁.choose (r - j)}, m ≤ (((N - 1).choose r))
theorem main : H1 → H2 → OMA.R_mo_230382_R1.H2 := by
  intro hA hB N r hN hr hrN
  by_cases h : N = 5000
  · exact hA N r hN hr hrN h
  · exact hB N r hN hr hrN h
end OMA.R_mo_230382_R1_H2_R1
