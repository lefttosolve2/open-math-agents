import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1
import Mathlib

/-!
# Recovering real-exponent inverse sum-product bounds from integer moment thresholds

Given the integer moment assertion for every `k ≥ 3` and any `0 < ε < 1`, setting
`k = max 3 ⌈2 / ε⌉₊` gives `2 / k ≤ ε` and `1 / k ≤ ε / 2`. Setting `c = 1 / M` transfers
`max |A+A| |A*A| < c * |A|^(2 - ε)` to `(M * max |A+A| |A*A|)^k < |A|^(2k - 2)` and recovers
`|A|^(2 - ε / 2) ≤ |I|^2` from `|A|^(2k - 1) ≤ (|I|^2)^k`.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R2_H2_R1.H1 := by
  intro hmom ε hε0 _
  let k : ℕ := max 3 ⌈2 / ε⌉₊
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2k_le : 2 / (k : ℝ) ≤ ε := by
    have h1 : 2 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast le_max_right 3 ⌈2 / ε⌉₊)
    have h2 : 2 ≤ (k : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have h1k_le : 1 / (k : ℝ) ≤ ε / 2 := by
    have h2 : 2 ≤ ε * (k : ℝ) := (div_le_iff₀ hk_pos).mp h2k_le
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    linarith
  obtain ⟨K, M, hM1, hA⟩ := hmom k hk3
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨K, 1 / (M : ℝ), by positivity, fun A hA2 hmax => ?_⟩
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hpow_lt_R : ((M * max (A + A).card (A * A).card : ℕ) : ℝ) ^ k <
      ((A.card ^ (2 * k - 2) : ℕ) : ℝ) := by
    have h1 : (max (A + A).card (A * A).card : ℝ) <
        (1 / (M : ℝ)) * (A.card : ℝ) ^ (2 - 2 / (k : ℝ)) := by
      have hmono : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 - 2 / (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
      exact lt_of_lt_of_le hmax (mul_le_mul_of_nonneg_left hmono (by positivity))
    have h2 : (M : ℝ) * (max (A + A).card (A * A).card : ℝ) <
        (A.card : ℝ) ^ (2 - 2 / (k : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left h1 hM_pos
      rwa [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at hmul
    have h3 : ((M : ℝ) * (max (A + A).card (A * A).card : ℝ)) ^ k <
        ((A.card : ℝ) ^ (2 - 2 / (k : ℝ))) ^ k :=
      pow_lt_pow_left₀ h2 (by positivity) (by omega : k ≠ 0)
    have h4 : ((A.card : ℝ) ^ (2 - 2 / (k : ℝ))) ^ k = ((A.card ^ (2 * k - 2) : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hA_pos.le]
      have hexp : (2 - 2 / (k : ℝ)) * (k : ℝ) = ((2 * k - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]
        push_cast
        field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_natCast]
      push_cast
      rfl
    rw [h4] at h3
    push_cast at h3 ⊢
    exact h3
  have hpow_lt : (M * max (A + A).card (A * A).card) ^ k < A.card ^ (2 * k - 2) := by
    exact_mod_cast hpow_lt_R
  obtain ⟨I, a, d, hd, hI, hIpow⟩ := hA A hA2 hpow_lt
  refine ⟨I, a, d, hd, hI, ?_⟩
  have hIpow_R : ((A.card : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k ≤ ((I.card : ℝ) ^ 2) ^ k := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hA_pos.le]
    have hexp : (2 - 1 / (k : ℝ)) * (k : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      push_cast
      field_simp [hk_pos.ne']
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hIpow
  have hroot : (A.card : ℝ) ^ (2 - 1 / (k : ℝ)) ≤ (I.card : ℝ) ^ 2 :=
    le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hIpow_R
  have hmono2 : (A.card : ℝ) ^ (2 - ε / 2) ≤ (A.card : ℝ) ^ (2 - 1 / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  exact hmono2.trans hroot
