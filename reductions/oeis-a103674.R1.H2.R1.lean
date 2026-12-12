import OMAReductions.R_oeis_a103674_R1
import Mathlib
namespace OMA.R_oeis_a103674_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 1500 < n → n = 1501 → (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n.factorial).reverse
def H2 : Prop := ∀ n : ℕ, 1500 < n → n ≠ 1501 → (Nat.digits 2 720).reverse <:+: (Nat.digits 2 n.factorial).reverse
theorem main : H1 → H2 → OMA.R_oeis_a103674_R1.H2 := by
  intro h1 h2 n h1500
  by_cases h : n = 1501
  · exact h1 n h1500 h
  · exact h2 n h1500 h
end OMA.R_oeis_a103674_R1_H2_R1
