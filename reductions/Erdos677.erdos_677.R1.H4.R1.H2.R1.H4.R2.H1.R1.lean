/-
Erdős Problem #677 — High-m Quadratic Strip Band Split (≤ 2^28, [2^28, 2^30], [2^30, 2^31], [2^31, 2^32])
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1

/-- Quadratic strip band `324 * k ≤ m ≤ min (4 * k ^ 2) (2 ^ 28)`. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → m ≤ min (4 * k ^ 2) 268435456 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Quadratic strip band `2 ^ 28 ≤ m ≤ min (4 * k ^ 2) (2 ^ 30)`. -/
def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 268435456 ≤ m → m ≤ min (4 * k ^ 2) 1073741824 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Quadratic strip band `2 ^ 30 ≤ m ≤ min (4 * k ^ 2) (2 ^ 31)`. -/
def H3 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 1073741824 ≤ m → m ≤ min (4 * k ^ 2) 2147483648 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Quadratic strip band `2 ^ 31 ≤ m ≤ min (4 * k ^ 2) (2 ^ 32)`. -/
def H4 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 2147483648 ≤ m → m ≤ min (4 * k ^ 2) 4294967296 →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2.H1 := by
  intro h1 h2 h3 h4 k m n hk hmn h324 hstrip _hq _hqd _hlin
  have hm4k2 : m ≤ 4 * k ^ 2 := le_trans hstrip (min_le_left _ _)
  have hm32 : m ≤ 4294967296 := by
    have h := le_trans hstrip (min_le_right _ _)
    have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
    omega
  by_cases hm28 : m ≤ 268435456
  · exact h1 k m n hk hmn h324 (le_min hm4k2 hm28)
  · by_cases hm30 : m ≤ 1073741824
    · exact h2 k m n hk hmn (by omega) (le_min hm4k2 hm30)
    · by_cases hm31 : m ≤ 2147483648
      · exact h3 k m n hk hmn (by omega) (le_min hm4k2 hm31)
      · exact h4 k m n hk hmn (by omega) (le_min hm4k2 hm32)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H1_R1
