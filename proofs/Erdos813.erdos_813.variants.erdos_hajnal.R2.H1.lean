import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2
import Mathlib

/-!
# Proof of `Erdos813.erdos_813.variants.erdos_hajnal.R2.H1`

Bridge with big-O constant `C ≥ 1`: `n ≤ C h³ ≤ (C h)³` gives `n^(1/3) ≤ C h`, and
`h² ≤ C n ≤ (C n^(1/2))²` gives `h ≤ C n^(1/2)`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H1 := by
  rintro ⟨C, N₀, hC1, h⟩
  have hCR : (1:ℝ) ≤ C := by exact_mod_cast hC1
  constructor
  · apply Asymptotics.IsBigO.of_bound (C:ℝ)
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨h1, _⟩ := h n hn
    have hx : (0:ℝ) ≤ (C:ℝ) * (Erdos813.h n : ℝ) := by positivity
    have hh : (0:ℝ) ≤ (Erdos813.h n : ℝ) := Nat.cast_nonneg _
    have hcube : (n:ℝ) ≤ ((C:ℝ) * (Erdos813.h n : ℝ)) ^ 3 := by
      have h1' : (n:ℝ) ≤ (C:ℝ) * (Erdos813.h n : ℝ) ^ 3 := by exact_mod_cast h1
      have hC3 : (C:ℝ) ≤ (C:ℝ) ^ 3 := by
        have h2 : (1:ℝ) ≤ (C:ℝ) ^ 2 := by nlinarith
        nlinarith
      have : (C:ℝ) * (Erdos813.h n : ℝ) ^ 3 ≤ (C:ℝ) ^ 3 * (Erdos813.h n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hC3 (by positivity)
      rw [mul_pow]; linarith
    have hr : (n:ℝ) ^ (1 / 3 : ℝ) ≤ (C:ℝ) * (Erdos813.h n : ℝ) := by
      calc (n:ℝ) ^ (1 / 3 : ℝ) ≤ (((C:ℝ) * (Erdos813.h n : ℝ)) ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcube (by norm_num)
        _ = (C:ℝ) * (Erdos813.h n : ℝ) := by
            rw [one_div, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.pow_rpow_inv_natCast hx (by norm_num)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hh]
    exact hr
  · apply Asymptotics.IsBigO.of_bound (C:ℝ)
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨_, h2⟩ := h n hn
    have hs : (0:ℝ) ≤ (n:ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hsq : ((n:ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have h2' : (Erdos813.h n : ℝ) ^ 2 ≤ (C:ℝ) * n := by exact_mod_cast h2
    have hb : (Erdos813.h n : ℝ) ≤ (C:ℝ) * (n:ℝ) ^ (1 / 2 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
      rw [mul_pow, hsq]
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hs]
    exact hb
