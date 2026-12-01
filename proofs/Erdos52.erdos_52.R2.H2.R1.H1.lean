import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1
import Mathlib

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R2_H2_R1.H1 := by
  intro h2 ε hε _
  let k : ℕ := max 3 ⌈2 / ε⌉₊
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk_ne : k ≠ 0 := by omega
  have h2le : 2 ≤ (k : ℝ) * ε := by
    have hceil : 2 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hmul := mul_le_mul_of_nonneg_right hceil hε.le
    rwa [div_mul_cancel₀ 2 hε.ne'] at hmul
  obtain ⟨K, M, hM1, hk⟩ := h2 k hk3
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  refine ⟨K, (M : ℝ)⁻¹, inv_pos.mpr hM_pos, fun A hA2 hX => ?_⟩
  set X : ℕ := max (A + A).card (A * A).card
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hMX : (M : ℝ) * (X : ℝ) < (A.card : ℝ) ^ (2 - ε) := by
    have hXR : (X : ℝ) < (M : ℝ)⁻¹ * (A.card : ℝ) ^ (2 - ε) := by
      simpa [X, Nat.cast_max] using hX
    have hlt := mul_lt_mul_of_pos_left hXR hM_pos
    rwa [mul_inv_cancel_left₀ hM_pos.ne'] at hlt
  have hMX_pow : ((M : ℝ) * (X : ℝ)) ^ k < (A.card : ℝ) ^ (2 * k - 2) := by
    have h1 : ((M : ℝ) * (X : ℝ)) ^ k < ((A.card : ℝ) ^ (2 - ε)) ^ k :=
      pow_lt_pow_left₀ hMX (by positivity) hk_ne
    have h2' : ((A.card : ℝ) ^ (2 - ε)) ^ k = (A.card : ℝ) ^ ((2 - ε) * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]
    have hexp1 : (2 - ε) * (k : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := by
      have hk2 : 2 ≤ 2 * k := by omega
      rw [Nat.cast_sub hk2]
      push_cast
      linarith
    have h3 : (A.card : ℝ) ^ ((2 - ε) * (k : ℝ)) ≤ (A.card : ℝ) ^ (2 * k - 2) := by
      calc (A.card : ℝ) ^ ((2 - ε) * (k : ℝ))
          ≤ (A.card : ℝ) ^ ((2 * k - 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hexp1
        _ = (A.card : ℝ) ^ (2 * k - 2) := Real.rpow_natCast _ _
    linarith
  have hMX_nat : (M * X) ^ k < A.card ^ (2 * k - 2) := by exact_mod_cast hMX_pow
  obtain ⟨I, a, d, hd, hI, hcard⟩ := hk A hA2 hMX_nat
  refine ⟨I, a, d, hd, hI, ?_⟩
  have hpow_le : ((A.card : ℝ) ^ (2 - ε / 2)) ^ k ≤ ((I.card : ℝ) ^ 2) ^ k := by
    have hexp2 : (2 - ε / 2) * (k : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
      have hk1 : 1 ≤ 2 * k := by omega
      rw [Nat.cast_sub hk1]
      push_cast
      linarith
    have hcardR : (A.card : ℝ) ^ (2 * k - 1) ≤ ((I.card : ℝ) ^ 2) ^ k := by
      exact_mod_cast hcard
    calc ((A.card : ℝ) ^ (2 - ε / 2)) ^ k
        = (A.card : ℝ) ^ ((2 - ε / 2) * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nn]
      _ ≤ (A.card : ℝ) ^ ((2 * k - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hexp2
      _ = (A.card : ℝ) ^ (2 * k - 1) := Real.rpow_natCast _ _
      _ ≤ ((I.card : ℝ) ^ 2) ^ k := hcardR
  exact le_of_pow_le_pow_left₀ hk_ne (by positivity) hpow_le
