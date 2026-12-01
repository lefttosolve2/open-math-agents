import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  rintro ⟨k, A, hk1, hA1, h⟩
  have hk_ne : k ≠ 0 := by omega
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hinv_le : (k : ℝ)⁻¹ ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hk1R (inv_nonneg.mpr hkR_pos.le)
    rwa [mul_one, inv_mul_cancel₀ hkR_pos.ne'] at hmul
  refine ⟨(k : ℝ)⁻¹, (A : ℝ), inv_pos.mpr hkR_pos, hinv_le, by exact_mod_cast hA1,
    fun n m G S hn hc1 hc2 hc3 hc4 => ?_⟩
  have hpow : (S.card : ℝ) ^ k ≤ (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast h n m G S hn hc1 hc2 hc3 hc4
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hexp : (2 - (k : ℝ)⁻¹) * (k : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
    have hk2 : 1 ≤ 2 * k := by omega
    rw [Nat.cast_sub hk2]
    push_cast
    rw [sub_mul, inv_mul_cancel₀ hkR_pos.ne']
  have hrhs : ((A : ℝ) * (n : ℝ) ^ (2 - (k : ℝ)⁻¹)) ^ k = (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 - (k : ℝ)⁻¹)) k,
      ← Real.rpow_mul hn_nn, hexp, Real.rpow_natCast]
  have hpow' : (S.card : ℝ) ^ k ≤ ((A : ℝ) * (n : ℝ) ^ (2 - (k : ℝ)⁻¹)) ^ k := by
    linarith
  exact le_of_pow_le_pow_left₀ hk_ne (by positivity) hpow'
