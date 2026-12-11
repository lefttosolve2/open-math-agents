import OMAReductions.R_oeis_a306431_R1
import Mathlib
namespace OMA.R_oeis_a306431_R1_H1_R1
open OMA.S_oeis_a306431
def H1 : Prop := ∀ x : ℕ, 1 < x → ¬ Squarefree x → x = 4 → ¬ x ∣ G x
def H2 : Prop := ∀ x : ℕ, 1 < x → ¬ Squarefree x → x ≠ 4 → ¬ x ∣ G x
theorem main : H1 → H2 → OMA.R_oeis_a306431_R1.H1 := by
  intro h1 h2 x hx hns
  by_cases h : x = 4
  · exact h1 x hx hns h
  · exact h2 x hx hns h
end OMA.R_oeis_a306431_R1_H1_R1
