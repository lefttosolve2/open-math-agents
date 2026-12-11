import OMAReductions.R_oeis_a033933_R1
import Mathlib
namespace OMA.R_oeis_a033933_R1_H2_R1
def H1 : Prop := ∀ n m : ℕ, 3 ≤ n → n = 3 → IsLeast {k : ℕ | (n.factorial - k).Prime} m → m < (n + 1) ^ 2
def H2 : Prop := ∀ n m : ℕ, 3 ≤ n → n ≠ 3 → IsLeast {k : ℕ | (n.factorial - k).Prime} m → m < (n + 1) ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a033933_R1.H2 := by
  intro h1 h2 n m hn hleast
  by_cases h : n = 3
  · exact h1 n m hn h hleast
  · exact h2 n m hn h hleast
end OMA.R_oeis_a033933_R1_H2_R1
