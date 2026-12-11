import OMAReductions.R_oeis_a276835_R1
import Mathlib
namespace OMA.R_oeis_a276835_R1_H2_R1
open OMA.S_oeis_a276835
def H1 : Prop := ∀ n : ℕ, 3 < n → F n = (n : ℚ) → n.Prime
def H2 : Prop := ∀ n : ℕ, 3 < n → F n = (n : ℚ) → (n - 2).Prime
theorem main : H1 → H2 → OMA.R_oeis_a276835_R1.H2 := by
  intro h1 h2 n h3 hF
  exact ⟨h1 n h3 hF, h2 n h3 hF⟩
end OMA.R_oeis_a276835_R1_H2_R1
