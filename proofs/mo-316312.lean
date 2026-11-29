import OMAStatements.S_mo_316312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw hα0 hα1
  dsimp only
  set t := min (1 : ℝ) (α / (w * (1 - α)))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hα0 (mul_pos hw0 h1α))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hpow_pos : 0 < t ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos ht0 _
  rw [le_div_iff₀ hpow_pos, Finset.sum_mul]
  calc
    ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * w ^ i * t ^ (α * (n : ℝ))
      ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
          (n.choose i : ℝ) * w ^ i * t ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        have hle : (i : ℝ) ≤ α * (n : ℝ) := (Finset.mem_filter.mp hi).2
        have h1 : t ^ (α * (n : ℝ)) ≤ t ^ (i : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hle
        rw [Real.rpow_natCast] at h1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * w ^ i * t ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _
        positivity
    _ = (1 + w * t) ^ n := by
        rw [add_comm 1 (w * t), add_pow]
        apply Finset.sum_congr rfl
        intro i _
        rw [one_pow, mul_one, mul_pow]
        ring
