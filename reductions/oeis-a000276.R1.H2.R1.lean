import OMAReductions.R_oeis_a000276_R1
import Mathlib

/-! Split the four-term variable-coefficient recurrence at its base. -/

namespace OMA.R_oeis_a000276_R1_H2_R1

open OMA.S_oeis_a000276

def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n = 7 → a n+2*(-(n:ℚ)+2)*a (n-1)+
    ((n:ℚ)^2-6*(n:ℚ)+10)*a (n-2)+((n:ℚ)-3)*((n:ℚ)-4)*a (n-3)=0
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → n ≠ 7 → a n+2*(-(n:ℚ)+2)*a (n-1)+
    ((n:ℚ)^2-6*(n:ℚ)+10)*a (n-2)+((n:ℚ)-3)*((n:ℚ)-4)*a (n-3)=0
theorem main : H1 → H2 → OMA.R_oeis_a000276_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 7
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a000276_R1_H2_R1
