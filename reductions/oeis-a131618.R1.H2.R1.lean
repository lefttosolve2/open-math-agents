import OMAReductions.R_oeis_a131618_R1
import Mathlib
namespace OMA.R_oeis_a131618_R1_H2_R1
def H1 : Prop := ∀ k : ℕ, 50000 < k → k = 50001 → 4 ∈ Nat.digits 10 (3 ^ k)
def H2 : Prop := ∀ k : ℕ, 50000 < k → k ≠ 50001 → 4 ∈ Nat.digits 10 (3 ^ k)
theorem main : H1 → H2 → OMA.R_oeis_a131618_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 50001
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a131618_R1_H2_R1
