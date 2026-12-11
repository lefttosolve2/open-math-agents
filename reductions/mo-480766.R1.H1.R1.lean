import OMAReductions.R_mo_480766_R1
import Mathlib
namespace OMA.R_mo_480766_R1_H1_R1
def H1 : Prop := (-1 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (-1 : ℤ) ^ 2 + 1 ≠ 0
def H2 : Prop := (0 : ℤ) ^ 4 + (-1 : ℤ) ^ 3 + (0 : ℤ) ^ 2 + 1 = 0
theorem main : H1 → H2 → OMA.R_mo_480766_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_mo_480766_R1_H1_R1
