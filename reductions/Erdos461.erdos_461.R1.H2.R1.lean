import OMAReductions.R_Erdos461_erdos_461_R1
import Mathlib
namespace OMA.R_Erdos461_erdos_461_R1_H2_R1

open Filter Erdos461

def H1 : Prop := ∀ n t : ℕ, 0 < t → t = 1 → 0 < f n t
def H2 : Prop := ∀ n t : ℕ, 0 < t → t ≠ 1 → 0 < f n t
theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R1.H2 := by
  intro h1 h2 n t ht
  by_cases h : t = 1
  · exact h1 n t ht h
  · exact h2 n t ht h
end OMA.R_Erdos461_erdos_461_R1_H2_R1
