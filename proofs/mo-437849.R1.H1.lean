import OMAReductions.R_mo_437849_R1
import Mathlib

open Filter
open OMA.S_mo_437849

theorem OMA.solution : OMA.R_mo_437849_R1.H1 := by
  intro h2
  filter_upwards [h2, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  obtain ⟨n, d, hn, h1, h1', hd, h3, h4⟩ := hx
  have e : (d : ℝ) = ((d : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have e2 : (8 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨n, d, hn, h1, h1', hd, ?_, ?_⟩
  · calc x ^ ((1 : ℝ) / 3) ≤ ((d : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hx0 h3 (by norm_num)
      _ = (d : ℝ) := e.symm
  · calc (d : ℝ) = ((d : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := e
      _ ≤ (8 * x) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = (8 : ℝ) ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hx0
      _ = 2 * x ^ ((1 : ℝ) / 3) := by rw [e2]
