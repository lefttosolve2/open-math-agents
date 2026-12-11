import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1
import Mathlib
namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n = 4 → OeisA105751.a n ≠ 0
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → n ≠ 4 → OeisA105751.a n ≠ 0
theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 4
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H2_R1
