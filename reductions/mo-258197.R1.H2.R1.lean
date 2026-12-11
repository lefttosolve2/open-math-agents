import OMAReductions.R_mo_258197_R1
import Mathlib
namespace OMA.R_mo_258197_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → 100 < n → n = 101 → 2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → 100 < n → n ≠ 101 → 2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card
theorem main : H1 → H2 → OMA.R_mo_258197_R1.H2 := by
  intro h1 h2 n hn h100
  by_cases h : n = 101
  · exact h1 n hn h100 h
  · exact h2 n hn h100 h
end OMA.R_mo_258197_R1_H2_R1
