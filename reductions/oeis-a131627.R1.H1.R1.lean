import OMAReductions.R_oeis_a131627_R1
import Mathlib
namespace OMA.R_oeis_a131627_R1_H1_R1
def H1 : Prop := ¬ 1 ∈ Nat.digits 10 (3 ^ 43)
def H2 : Prop := ∀ k : ℕ, 43 < k → k ≤ 50000 → 1 ∈ Nat.digits 10 (3 ^ k)
theorem main : H1 → H2 → OMA.R_oeis_a131627_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a131627_R1_H1_R1
