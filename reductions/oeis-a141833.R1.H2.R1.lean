import OMAReductions.R_oeis_a141833_R1
import Mathlib
namespace OMA.R_oeis_a141833_R1_H2_R1
open OMA.S_oeis_a141833
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → 200 < n → 2 ≤ zar n
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → 200 < n → zar n ≤ 5
theorem main : H1 → H2 → OMA.R_oeis_a141833_R1.H2 := by
  intro h1 h2 n h2n h200
  exact ⟨h1 n h2n h200, h2 n h2n h200⟩
end OMA.R_oeis_a141833_R1_H2_R1
