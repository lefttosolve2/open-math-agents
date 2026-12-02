import OMAReductions.R_Erdos1086_erdos_1086_variants_raz_sharir_R2
import Mathlib

-- Step Erdos1086.erdos_1086.variants.raz_sharir.R2.H1: hypothesis H1 of reduction
-- Erdos1086.erdos_1086.variants.raz_sharir.R2 (the bridge from the integer core
-- `g n ^ 9 ≤ C * n ^ 20` to the real bound `g n = O(n ^ (20/9))`, by taking ninth roots).
-- Credit: @noneNAME114

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1086_erdos_1086_variants_raz_sharir_R2.H1 := by
  rintro ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) ^ (1 / 9 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n _hn
  have h9 : (Erdos1086.g n : ℝ) ^ 9 ≤ (C : ℝ) * (n : ℝ) ^ 20 := by
    have h := hC n
    calc (Erdos1086.g n : ℝ) ^ 9 = ((Erdos1086.g n ^ 9 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((C * n ^ 20 : ℕ) : ℝ) := by exact_mod_cast h
      _ = (C : ℝ) * (n : ℝ) ^ 20 := by push_cast; ring
  have hB : ((C : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (20 / 9 : ℝ)) ^ 9
      = (C : ℝ) * (n : ℝ) ^ 20 := by
    rw [mul_pow]
    have e1 : ((C : ℝ) ^ (1 / 9 : ℝ)) ^ 9 = (C : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg C),
        show (1 / 9 : ℝ) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have e2 : ((n : ℝ) ^ (20 / 9 : ℝ)) ^ 9 = (n : ℝ) ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
        show (20 / 9 : ℝ) * ((9 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1, e2]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  apply le_of_pow_le_pow_left₀ (by norm_num : (9 : ℕ) ≠ 0) (by positivity)
  rw [hB]
  exact h9
