import OMAReductions.R_oeis_a223734_R1
import Mathlib
namespace OMA.R_oeis_a223734_R1_H1_R1
open OMA.S_oeis_a223734
def H1 : Prop := IsTerm 4075
def H2 : Prop := ∀ n : ℕ, 4075 < n → n ≤ 6000 → ¬ IsTerm n
theorem main : H1 → H2 → OMA.R_oeis_a223734_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_oeis_a223734_R1_H1_R1
