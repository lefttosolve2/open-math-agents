import OMAReductions.R_oeis_a280134_R1
import Mathlib
namespace OMA.R_oeis_a280134_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n ≤ 30000 → n = 11 → 0 < OMA.S_oeis_a280134.a n
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → n ≤ 30000 → n ≠ 11 → 0 < OMA.S_oeis_a280134.a n
theorem main : H1 → H2 → OMA.R_oeis_a280134_R1.H1 := by
  intro h1 h2 n h11 h30000
  by_cases h : n = 11
  · exact h1 n h11 h30000 h
  · exact h2 n h11 h30000 h
end OMA.R_oeis_a280134_R1_H1_R1
