import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R1
import Mathlib
namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H1_R1
open scoped ENNReal Cardinal
open Set MeasureTheory
def H1 : Prop := ∃ R : Subfield ℝ, dimH (R : Set ℝ) = 0
def H2 : Prop := ∃ R : Subfield ℝ, dimH (R : Set ℝ) = 1
theorem main : H1 → H2 → OMA.R_Erdos1154_erdos_1154_parts_ii_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_Erdos1154_erdos_1154_parts_ii_R1_H1_R1
