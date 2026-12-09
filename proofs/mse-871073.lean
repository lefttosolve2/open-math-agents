import OMAStatements.S_mse_871073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_871073.main := by
  have cub : ∀ a : ℝ, 0 ≤ a → (a ^ 3) ^ ((1 : ℝ) / 3) = a := by
    intro a ha
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hl : Filter.Tendsto (fun x : ℝ => -(1 / x ^ 2) - 2) Filter.atTop (nhds (-2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Filter.tendsto_pow_atTop two_ne_zero)).neg.sub_const 2
    rw [neg_zero, zero_sub] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have hx0 : 0 < x := by linarith
    have hx3 : (8 : ℝ) ≤ x ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have ha : 0 ≤ (x ^ 3 - 1) / x ^ 2 := div_nonneg (by linarith) (by positivity)
    have key : ((x ^ 3 - 1) / x ^ 2) ^ 3 ≤ x ^ 3 - 1 := by
      rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hx0 2) 3)]
      have h1 : (x ^ 3 - 1) ^ 2 ≤ (x ^ 2) ^ 3 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ x ^ 3 - 1)]
    have h2 : (x ^ 3 - 1) / x ^ 2 ≤ (x ^ 3 - 1) ^ ((1 : ℝ) / 3) := by
      calc (x ^ 3 - 1) / x ^ 2 = (((x ^ 3 - 1) / x ^ 2) ^ 3) ^ ((1 : ℝ) / 3) := (cub _ ha).symm
        _ ≤ _ := Real.rpow_le_rpow (pow_nonneg ha 3) key (by norm_num)
    have hx0' : x ≠ 0 := hx0.ne'
    have e : (x ^ 3 - 1) / x ^ 2 = x - 1 / x ^ 2 := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hx3 : (8 : ℝ) ≤ x ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have h3 : (x ^ 3 - 1) ^ ((1 : ℝ) / 3) ≤ (x ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    rw [cub x hx0] at h3
    linarith
