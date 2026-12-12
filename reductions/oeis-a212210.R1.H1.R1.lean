import OMAReductions.R_oeis_a212210_R1
import Mathlib
namespace OMA.R_oeis_a212210_R1_H1_R1
def H1 : Prop := ∀ x y : ℕ, 1 < y → y ≤ 60 → y ≤ x → y = 2 → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
def H2 : Prop := ∀ x y : ℕ, 1 < y → y ≤ 60 → y ≤ x → y ≠ 2 → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
theorem main : H1 → H2 → OMA.R_oeis_a212210_R1.H1 := by
  intro h1 h2 x y hy h60 hxy
  by_cases h : y = 2
  · exact h1 x y hy h60 hxy h
  · exact h2 x y hy h60 hxy h
end OMA.R_oeis_a212210_R1_H1_R1
