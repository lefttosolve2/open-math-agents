import OMAReductions.R_oeis_a030700_R2
import Mathlib
namespace OMA.R_oeis_a030700_R2_H2_R1
def H1 : Prop := ∀ n : ℕ, 30000 < n → n = 30001 → 0 ∈ Nat.digits 10 (3 ^ n)
def H2 : Prop := ∀ n : ℕ, 30000 < n → n ≠ 30001 → 0 ∈ Nat.digits 10 (3 ^ n)
theorem main : H1 → H2 → OMA.R_oeis_a030700_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 30001
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a030700_R2_H2_R1
