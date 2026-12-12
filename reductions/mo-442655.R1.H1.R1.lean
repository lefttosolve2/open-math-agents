import OMAReductions.R_mo_442655_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_mo_442655_R1_H1_R1

open OMA.S_mo_442655

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → (if Even n then Real.sqrt 2 else 2) ∈ radii n
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → (if Even n then Real.sqrt 2 else 2) ∈ radii n
theorem main : H1 → H2 → OMA.R_mo_442655_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_mo_442655_R1_H1_R1
