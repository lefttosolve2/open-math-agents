import OMAReductions.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

open Finset Real

/-! Split at the least admissible value. -/

namespace OMA.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 5000000 ≤ n → n ≤ ⌊exp 40⌋₊ → n = 5000000 → primorial n * n^(n^2) ≤ (n+1)^(n^2)
def H2 : Prop := ∀ n : ℕ, 5000000 ≤ n → n ≤ ⌊exp 40⌋₊ → n ≠ 5000000 → primorial n * n^(n^2) ≤ (n+1)^(n^2)
theorem main : H1 → H2 → OMA.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 5000000
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
