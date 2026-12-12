/-
Erdős Problem #677 — High-m Quadratic Strip Band [2^31, 2^32] Two-Way Split
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1_H4_R1

/-- Quadratic strip band `2 ^ 31 ≤ m ≤ min (4 * k ^ 2) 3127438732`. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 2147483648 ≤ m → m ≤ min (4 * k ^ 2) 3127438732 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Quadratic strip band `3127438733 ≤ m ≤ min (4 * k ^ 2) (2 ^ 32)`. -/
def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 3127438733 ≤ m → m ≤ min (4 * k ^ 2) 4294967296 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1.H4 := by
  intro h1 h2 k m n hk hmn hlo hstrip
  have hm4k2 : m ≤ 4 * k ^ 2 := le_trans hstrip (min_le_left _ _)
  have hm32 : m ≤ 4294967296 := le_trans hstrip (min_le_right _ _)
  by_cases hm : m ≤ 3127438732
  · exact h1 k m n hk hmn hlo (le_min hm4k2 hm)
  · exact h2 k m n hk hmn (by omega) (le_min hm4k2 hm32)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1_H4_R1
