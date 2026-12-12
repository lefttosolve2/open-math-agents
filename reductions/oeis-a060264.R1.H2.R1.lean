import OMAReductions.R_oeis_a060264_R1
import Mathlib

/-! Split at the least n above 2. -/

namespace OMA.R_oeis_a060264_R1_H2_R1

open OMA.S_oeis_a060264

def H1 : Prop := ∀ n : ℕ, 2 < n → n = 3 → ∀ p ∈ {p : ℕ | p.Prime ∧ Set.InjOn (fun i : ℕ => i ^ 2 % p) (Set.Icc 1 n)}, a n ≤ p
def H2 : Prop := ∀ n : ℕ, 2 < n → n ≠ 3 → ∀ p ∈ {p : ℕ | p.Prime ∧ Set.InjOn (fun i : ℕ => i ^ 2 % p) (Set.Icc 1 n)}, a n ≤ p
theorem main : H1 → H2 → OMA.R_oeis_a060264_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 3
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a060264_R1_H2_R1
