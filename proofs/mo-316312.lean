import OMAStatements.S_mo_316312
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw ha ha'
  dsimp only
  let t := min 1 (α / (w * (1 - α)))
  change (∑ i ∈ (range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
    (n.choose i : ℝ) * w ^ i) ≤ (1 + w * t) ^ n / t ^ (α * n)
  have hw' : 0 < w := by linarith
  have ht : 0 < t := lt_min zero_lt_one (div_pos ha (mul_pos hw' (sub_pos.mpr ha')))
  have ht' : t ≤ 1 := min_le_left _ _
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).2
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ (range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * (w * t) ^ i := by
      apply sum_le_sum
      intro i hi
      have hpow := Real.rpow_le_rpow_of_exponent_ge ht ht' (mem_filter.mp hi).2
      rw [Real.rpow_natCast] at hpow
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (w * t) ^ i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by
      rw [add_comm 1, add_pow]
      simp [mul_comm]
