import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  let k : ℕ := ⌈1 / ε⌉₊ + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have h1le : 1 ≤ (k : ℝ) * ε := by
    have hceil : 1 / ε ≤ (k : ℝ) := by
      calc 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
        _ ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ _
    have hmul := mul_le_mul_of_nonneg_right hceil hε.le
    rwa [div_mul_cancel₀ 1 hε.ne'] at hmul
  refine ⟨k, hk_pos, fun x B hxB => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_pow (Nat.succ_ne_zero k)]
    exact Nat.zero_le _
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx0
    have hx_nn : (0 : ℝ) ≤ (x : ℝ) := by positivity
    have hexp : ((k + 1 : ℕ) : ℝ) ≤ (1 + ε) * (k : ℝ) := by
      push_cast
      linarith
    have hR : (x : ℝ) ^ (k + 1) ≤ (B : ℝ) ^ k := by
      calc (x : ℝ) ^ (k + 1)
          = (x : ℝ) ^ ((k + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (x : ℝ) ^ ((1 + ε) * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hexp
        _ = ((x : ℝ) ^ (1 + ε)) ^ k := by rw [Real.rpow_mul hx_nn, Real.rpow_natCast]
        _ ≤ (B : ℝ) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hx_nn _) hxB k
    exact_mod_cast hR
