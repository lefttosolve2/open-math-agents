import OMAReductions.R_oeis_a109904_R1
import Mathlib
namespace OMA.R_oeis_a109904_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a109904.a n).Prime
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 5 ≤ OMA.S_oeis_a109904.a n
theorem main : H1 → H2 → OMA.R_oeis_a109904_R1.H1 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩
end OMA.R_oeis_a109904_R1_H1_R1
