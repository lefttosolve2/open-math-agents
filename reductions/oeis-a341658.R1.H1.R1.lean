import OMAReductions.R_oeis_a341658_R1
import Mathlib
namespace OMA.R_oeis_a341658_R1_H1_R1
def H1 : Prop := (13 : ℕ).Prime ∧ (13 ^ 2 - 1).divisors.card = 32
def H2 : Prop := (17 : ℕ).Prime ∧ (17 ^ 2 - 1).divisors.card = 32
theorem main : H1 → H2 → OMA.R_oeis_a341658_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩
end OMA.R_oeis_a341658_R1_H1_R1
