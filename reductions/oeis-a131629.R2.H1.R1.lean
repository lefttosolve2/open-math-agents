import OMAReductions.R_oeis_a131629_R2
import Mathlib
namespace OMA.R_oeis_a131629_R2_H1_R1
def H1 : Prop := ¬ 3 ∈ Nat.digits 10 (3 ^ 84)
def H2 : Prop := ∀ k : ℕ, 84 < k → k ≤ 16000 → 3 ∈ Nat.digits 10 (3 ^ k)
theorem main : H1 → H2 → OMA.R_oeis_a131629_R2.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a131629_R2_H1_R1
