import OMAReductions.R_oeis_a039799_R1
import Mathlib
namespace OMA.R_oeis_a039799_R1_H2_R1

open OMA.S_oeis_a039799

def H1 : Prop := ∀ n : ℕ, 14 ≤ n → n = 14 → ∀ m ∈ commonSumCounts n, m ≤ 2 * n - 11
def H2 : Prop := ∀ n : ℕ, 14 ≤ n → n ≠ 14 → ∀ m ∈ commonSumCounts n, m ≤ 2 * n - 11
theorem main : H1 → H2 → OMA.R_oeis_a039799_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 14
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_oeis_a039799_R1_H2_R1
