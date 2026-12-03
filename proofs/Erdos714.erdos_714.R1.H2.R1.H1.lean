import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1
import Mathlib

-- Step Erdos714.erdos_714.R1.H2.R1.H1: hypothesis H1 of reduction Erdos714.erdos_714.R1.H2.R1

/-!
# Erdos714.erdos_714.R1.H2.R1.H1

Bridge: from `n ^ (2r - 1) ≤ C * E ^ r` with `C ≥ 1` we get `(1 / C) * n ^ (2 - 1 / r) ≤ E`,
by comparing `r`-th powers.
-/

namespace Erdos714Bridge

theorem key (r C n E : ℕ) (hr : 1 ≤ r) (hC : 1 ≤ C) (h : n ^ (2 * r - 1) ≤ C * E ^ r) :
    (1 / (C : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤ (E : ℝ) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hCpos : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA0 : 0 ≤ (1 / (C : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) := by positivity
  rw [← pow_le_pow_iff_left₀ hA0 (Nat.cast_nonneg E) (by omega : r ≠ 0)]
  have hexp : ((2 : ℝ) - 1 / (r : ℝ)) * (r : ℝ) = ((2 * r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), sub_mul, div_mul_cancel₀ (1 : ℝ) hrpos.ne']
    push_cast
    ring
  have hpow : ((n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))) ^ r = (n : ℝ) ^ (2 * r - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, hexp, Real.rpow_natCast]
  rw [mul_pow, hpow]
  have h' : ((n : ℝ)) ^ (2 * r - 1) ≤ C * (E : ℝ) ^ r := by exact_mod_cast h
  have hCr : (C : ℝ) ≤ (C : ℝ) ^ r := by
    calc (C : ℝ) = (C : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (C : ℝ) ^ r := pow_le_pow_right₀ hCpos hr
  have hCr0 : (0 : ℝ) < (C : ℝ) ^ r := by positivity
  calc (1 / (C : ℝ)) ^ r * (n : ℝ) ^ (2 * r - 1) ≤ (1 / (C : ℝ)) ^ r * (C * (E : ℝ) ^ r) := by
        gcongr
    _ = ((C : ℝ) / (C : ℝ) ^ r) * (E : ℝ) ^ r := by ring
    _ ≤ 1 * (E : ℝ) ^ r := by
        gcongr
        rw [div_le_one hCr0]
        exact hCr
    _ = (E : ℝ) ^ r := one_mul _

end Erdos714Bridge

open Filter SimpleGraph in
theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1.H1 := by
  intro h2 r hr
  obtain ⟨C, N, hC, hN⟩ := h2 r hr
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  refine ⟨1 / (C : ℝ), one_div_pos.mpr hCpos, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Erdos714Bridge.key r C n _ (by omega) hC (hN n hn)
