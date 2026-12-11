import OMAReductions.R_oeis_a030700_R2
import Mathlib
namespace OMA.R_oeis_a030700_R2_H1_R1
def H1 : Prop := ¬ 0 ∈ Nat.digits 10 (3 ^ 68)
def H2 : Prop := ∀ n : ℕ, 68 < n → n ≤ 30000 → 0 ∈ Nat.digits 10 (3 ^ n)
theorem main : H1 → H2 → OMA.R_oeis_a030700_R2.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a030700_R2_H1_R1
