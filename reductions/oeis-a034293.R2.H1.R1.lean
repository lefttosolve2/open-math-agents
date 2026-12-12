import OMAReductions.R_oeis_a034293_R2
import Mathlib
namespace OMA.R_oeis_a034293_R2_H1_R1
def H1 : Prop := ¬ 2 ∈ Nat.digits 10 (2 ^ 168)
def H2 : Prop := ∀ k : ℕ, 168 < k → k ≤ 30000 → 2 ∈ Nat.digits 10 (2 ^ k)
theorem main : H1 → H2 → OMA.R_oeis_a034293_R2.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a034293_R2_H1_R1
