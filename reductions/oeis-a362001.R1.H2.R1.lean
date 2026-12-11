import OMAReductions.R_oeis_a362001_R1
import Mathlib
namespace OMA.R_oeis_a362001_R1_H2_R1
open OMA.S_oeis_a362001
def H1 : Prop := ∀ k : ℕ, 350 < k → k = 351 → (Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))
def H2 : Prop := ∀ k : ℕ, 350 < k → k ≠ 351 → (Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))
theorem main : H1 → H2 → OMA.R_oeis_a362001_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 351
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a362001_R1_H2_R1
