import OMAReductions.R_DescartesNumber_descartes_number_unique_R1
import Mathlib
namespace OMA.R_DescartesNumber_descartes_number_unique_R1_H1_R1
def H1 : Prop := ∀ m w : ℕ, DescartesNumber.IsDescartesFactorization m w → IsSquare m
def H2 : Prop := ∀ m w : ℕ, DescartesNumber.IsDescartesFactorization m w → w % 4 = 1
theorem main : H1 → H2 → OMA.R_DescartesNumber_descartes_number_unique_R1.H1 := by
  intro h1 h2 m w h
  exact ⟨h1 m w h, h2 m w h⟩
end OMA.R_DescartesNumber_descartes_number_unique_R1_H1_R1
