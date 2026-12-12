import OMAReductions.R_oeis_a402036_R1
import Mathlib
namespace OMA.R_oeis_a402036_R1_H1_R1

open OMA.S_oeis_a402036

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 200 → n = 1 → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 200 → n ≠ 1 → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n
theorem main : H1 → H2 → OMA.R_oeis_a402036_R1.H1 := by
  intro h1 h2 n hn h200
  by_cases h : n = 1
  · exact h1 n hn h200 h
  · exact h2 n hn h200 h
end OMA.R_oeis_a402036_R1_H1_R1
