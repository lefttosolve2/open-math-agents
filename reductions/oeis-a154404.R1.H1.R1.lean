import OMAReductions.R_oeis_a154404_R1
import Mathlib
namespace OMA.R_oeis_a154404_R1_H1_R1

open OMA.S_oeis_a154404

def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 4 < n → n = 5 → 0 < a n
def H2 : Prop := ∀ n : ℕ, n ≤ 200 → 4 < n → n ≠ 5 → 0 < a n
theorem main : H1 → H2 → OMA.R_oeis_a154404_R1.H1 := by
  intro h1 h2 n hu h4
  by_cases hh : n = 5
  · exact h1 n hu h4 hh
  · exact h2 n hu h4 hh
end OMA.R_oeis_a154404_R1_H1_R1
