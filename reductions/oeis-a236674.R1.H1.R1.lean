import OMAReductions.R_oeis_a236674_R1
import Mathlib
namespace OMA.R_oeis_a236674_R1_H1_R1
def H1 : Prop := 4 ∉ Nat.digits 10 (3 ^ 106)
def H2 : Prop := ∀ n : ℕ, 106 < n → n ≤ 10106 → OMA.S_oeis_a236674.AllDigits n
theorem main : H1 → H2 → OMA.R_oeis_a236674_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a236674_R1_H1_R1
