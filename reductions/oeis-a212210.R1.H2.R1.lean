import OMAReductions.R_oeis_a212210_R1
import Mathlib
namespace OMA.R_oeis_a212210_R1_H2_R1
def H1 : Prop := ∀ x y : ℕ, 60 < y → y ≤ x → y = 61 → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
def H2 : Prop := ∀ x y : ℕ, 60 < y → y ≤ x → y ≠ 61 → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
theorem main : H1 → H2 → OMA.R_oeis_a212210_R1.H2 := by
  intro h1 h2 x y hy hxy
  by_cases h : y = 61
  · exact h1 x y hy hxy h
  · exact h2 x y hy hxy h
end OMA.R_oeis_a212210_R1_H2_R1
