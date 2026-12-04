import OMAReductions.R_Green86_green_86_R1_H2_R1
import Mathlib.Tactic
-- Step Green86.green_86.R1.H2.R1.H1: hypothesis H1 of reduction Green86.green_86.R1.H2.R1
-- Credit: @ehsanmok
-- Given 0 < c <= 1/2 take k = ceil (1/c) >= 2, so 1/k <= c. The hypothesis gives N^k <= |A| for the count N, hence
-- N = (N^k)^(1/k) <= |A|^(1/k) <= |A|^c (rpow monotone in the base, and in the exponent since |A| >= 1).

open Green86

theorem OMA.solution : OMA.R_Green86_green_86_R1_H2_R1.H1 := by
  intro h c hc hc2
  have hc1 : (1 : ℝ) < 1 / c := by rw [lt_div_iff₀ hc]; linarith
  have hk2 : 2 ≤ ⌈1 / c⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hc1)
  have hkpos : (0 : ℝ) < (⌈1 / c⌉₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌈1 / c⌉₊)
  have hkc : 1 / (⌈1 / c⌉₊ : ℝ) ≤ c := by
    rw [div_le_iff₀ hkpos]
    have := Nat.le_ceil (1 / c)
    rw [div_le_iff₀ hc] at this
    linarith
  obtain ⟨n0, hn0⟩ := h _ hk2
  refine ⟨max n0 1, fun A hA => ?_⟩
  obtain ⟨θ, hθ⟩ := hn0 A (le_of_max_le_left hA)
  refine ⟨θ, fun t => ?_⟩
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast le_of_max_le_right hA
  have hNk : ((numInInterval A θ t : ℕ) : ℝ) ^ ⌈1 / c⌉₊ ≤ (A.card : ℝ) := by exact_mod_cast hθ t
  calc ((numInInterval A θ t : ℕ) : ℝ)
      = (((numInInterval A θ t : ℕ) : ℝ) ^ (⌈1 / c⌉₊ : ℝ)) ^ (1 / (⌈1 / c⌉₊ : ℝ)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hkpos.ne', Real.rpow_one]
    _ ≤ (A.card : ℝ) ^ (1 / (⌈1 / c⌉₊ : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) (by rw [Real.rpow_natCast]; exact hNk) (by positivity)
    _ ≤ (A.card : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hA1 hkc
