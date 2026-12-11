import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a402155_R1_H3_R1

open OMA.S_oeis_a402155

def H1 : Prop := ∀ m : ℤ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → n = 1 → a n = -m → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = m
def H2 : Prop := ∀ m : ℤ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → n ≠ 1 → a n = -m → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = m
theorem main : H1 → H2 → OMA.R_oeis_a402155_R1.H3 := by
  intro h1 h2 m hm n hn
  by_cases h : n = 1
  · exact h1 m hm n hn h
  · exact h2 m hm n hn h
end OMA.R_oeis_a402155_R1_H3_R1
