import OMAReductions.R_oeis_a343387_R1
import Mathlib

/-! Split at 0: the least element of the finite range [0, 300]. -/

namespace OMA.R_oeis_a343387_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → n = 0 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n
def H2 : Prop := ∀ n : ℕ, n ≤ 300 → n ≠ 0 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n
theorem main : H1 → H2 → OMA.R_oeis_a343387_R1.H1 := by
  intro h1 h2 n h300
  by_cases h : n = 0
  · exact h1 n h300 h
  · exact h2 n h300 h
end OMA.R_oeis_a343387_R1_H1_R1
