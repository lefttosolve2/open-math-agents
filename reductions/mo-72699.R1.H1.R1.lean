import OMAReductions.R_mo_72699_R1
import Mathlib

/-! Split at the least n at or above 2. -/

namespace OMA.R_mo_72699_R1_H1_R1

open OMA.S_mo_72699

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n = 2 → (f n) ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≠ 2 → (f n) ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}
theorem main : H1 → H2 → OMA.R_mo_72699_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_mo_72699_R1_H1_R1
