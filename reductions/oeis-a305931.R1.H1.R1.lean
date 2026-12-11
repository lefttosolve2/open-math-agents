import OMAReductions.R_oeis_a305931_R1
import Mathlib
namespace OMA.R_oeis_a305931_R1_H1_R1
def H1 : Prop := ∀ k : ℕ, 68 < k → k ≤ 50000 → k = 69 → 0 ∈ Nat.digits 10 (3 ^ k)
def H2 : Prop := ∀ k : ℕ, 68 < k → k ≤ 50000 → k ≠ 69 → 0 ∈ Nat.digits 10 (3 ^ k)
theorem main : H1 → H2 → OMA.R_oeis_a305931_R1.H1 := by
  intro h1 h2 k h68 h50000
  by_cases h : k = 69
  · exact h1 k h68 h50000 h
  · exact h2 k h68 h50000 h
end OMA.R_oeis_a305931_R1_H1_R1
