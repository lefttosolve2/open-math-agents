import OMAReductions.R_oeis_a306431_R1
import Mathlib
namespace OMA.R_oeis_a306431_R1_H2_R1

open OMA.S_oeis_a306431

def H1 : Prop := ∀ x : ℕ, 1 < x → Squarefree x → x ∣ G x → x = 2 → x.Prime
def H2 : Prop := ∀ x : ℕ, 1 < x → Squarefree x → x ∣ G x → x ≠ 2 → x.Prime
theorem main : H1 → H2 → OMA.R_oeis_a306431_R1.H2 := by
  intro h1 h2 x hx hsf hdvd
  by_cases h : x = 2
  · exact h1 x hx hsf hdvd h
  · exact h2 x hx hsf hdvd h
end OMA.R_oeis_a306431_R1_H2_R1
