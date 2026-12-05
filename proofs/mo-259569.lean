import OMAStatements.S_mo_259569
import Mathlib

open Real Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun n => (2 : ℝ) ^ n * sin (π / 2 ^ n) := ⟨_, rfl⟩
  have hbn : ∀ n : ℕ, b n = (2 : ℝ) ^ n * sin (π / 2 ^ n) := fun n => by rw [hb]
  have hb0 : b 0 = 0 := by
    rw [hbn]
    simp
  have hterm : ∀ n : ℕ, (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) = b (n + 1) - b n := by
    intro n
    rw [hbn, hbn]
    have hθ : π / (2 : ℝ) ^ n = 2 * (π / 2 ^ (n + 1)) := by
      rw [pow_succ]
      field_simp
    rw [hθ, Real.sin_two_mul]
    ring
  have hnn : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) := by
    intro n
    have h1 : 0 ≤ π / (2 : ℝ) ^ (n + 1) := by positivity
    have h2 : π / (2 : ℝ) ^ (n + 1) ≤ π := div_le_self pi_pos.le (one_le_pow₀ (by norm_num))
    have h3 := sin_nonneg_of_nonneg_of_le_pi h1 h2
    have h4 := cos_le_one (π / (2 : ℝ) ^ (n + 1))
    have h5 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    exact mul_nonneg (mul_nonneg h5.le h3) (by linarith)
  refine (hasSum_iff_tendsto_nat_of_nonneg hnn π).mpr ?_
  have hfun : (fun N : ℕ => ∑ i ∈ Finset.range N, (2 : ℝ) ^ (i + 1) * sin (π / 2 ^ (i + 1)) *
      (1 - cos (π / 2 ^ (i + 1)))) = b := by
    funext N
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_range_sub, hb0, sub_zero]
  show Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (2 : ℝ) ^ (i + 1) * sin (π / 2 ^ (i + 1)) *
      (1 - cos (π / 2 ^ (i + 1)))) atTop (𝓝 π)
  rw [hfun]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hx : Tendsto (fun n : ℕ => π / (2 : ℝ) ^ n) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => π * (1 / 2 : ℝ) ^ n) atTop (𝓝 (π * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul π
      rw [mul_zero] at h1
      refine h1.congr (fun n => ?_)
      rw [one_div, inv_pow, div_eq_mul_inv]
    · refine Filter.Eventually.of_forall (fun n => ?_)
      show π / (2 : ℝ) ^ n ≠ 0
      positivity
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).comp hx
  have hlim : Tendsto (fun n : ℕ => π * ((π / (2 : ℝ) ^ n)⁻¹ • (sin (0 + π / (2 : ℝ) ^ n) - sin 0)))
      atTop (𝓝 (π * cos 0)) := hslope.const_mul π
  rw [cos_zero, mul_one] at hlim
  refine hlim.congr (fun n => ?_)
  rw [hbn, zero_add, sin_zero, sub_zero, smul_eq_mul]
  field_simp
