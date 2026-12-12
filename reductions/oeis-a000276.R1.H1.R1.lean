import OMAReductions.R_oeis_a000276_R1
import Mathlib
namespace OMA.R_oeis_a000276_R1_H1_R1

open OMA.S_oeis_a000276

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n = 6 → (-(n:ℚ)+2)*a n+((n:ℚ)-1)*(2*(n:ℚ)-5)*a (n-1)-
    ((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)*a (n-2)=0
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n ≠ 6 → (-(n:ℚ)+2)*a n+((n:ℚ)-1)*(2*(n:ℚ)-5)*a (n-1)-
    ((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)*a (n-2)=0
theorem main : H1 → H2 → OMA.R_oeis_a000276_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 6
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a000276_R1_H1_R1
