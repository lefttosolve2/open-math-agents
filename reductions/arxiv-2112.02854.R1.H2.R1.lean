import OMAReductions.R_arxiv_2112_02854_R1
import Mathlib

/-! Split at the least admissible d. -/

namespace OMA.R_arxiv_2112_02854_R1_H2_R1

open OMA.S_arxiv_2112_02854

def H1 : Prop := ∀ d : ℕ, 11 ≤ d → d = 11 → ∀ m ∈ {e : ENNReal | ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧ e = critExp w}, ((((d - 1 : ℕ) : ENNReal) / ((d - 2 : ℕ) : ENNReal))) ≤ m
def H2 : Prop := ∀ d : ℕ, 11 ≤ d → d ≠ 11 → ∀ m ∈ {e : ENNReal | ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧ e = critExp w}, ((((d - 1 : ℕ) : ENNReal) / ((d - 2 : ℕ) : ENNReal))) ≤ m
theorem main : H1 → H2 → OMA.R_arxiv_2112_02854_R1.H2 := by
  intro hA hB d h11
  by_cases h : d = 11
  · exact hA d h11 h
  · exact hB d h11 h
end OMA.R_arxiv_2112_02854_R1_H2_R1
