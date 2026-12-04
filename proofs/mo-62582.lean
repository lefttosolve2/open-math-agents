import OMAStatements.S_mo_62582

namespace OMA.P_mo_62582

open OMA.S_mo_62582 Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_62582.main := by
  have hval_eq : ∀ k : ℝ, 1 < k →
      value k = k * (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) := by
    intro k hk
    have hk2 : 0 < k ^ 2 - 1 := by nlinarith
    have h2k2 : 0 < 2 * k ^ 2 - 1 := by nlinarith
    have hu_pos : 0 < u k := Real.sqrt_pos.mpr hk2
    have hv_pos : 0 < v k := Real.sqrt_pos.mpr h2k2
    have hnum_eq : Real.sqrt (2 / (k ^ 2 - 1)) + Real.sqrt (1 / (2 * k ^ 2 - 1)) =
        Real.sqrt 2 / u k + 1 / v k := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one]
      rfl
    have hA_pos : 0 < Real.sqrt 2 / u k + 1 / v k := by positivity
    have hB_pos : 0 < Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 := by positivity
    unfold value radius
    rw [hnum_eq, add_sub_cancel_right]
    field_simp [hA_pos.ne', hB_pos.ne', (show k ≠ 0 by linarith)]
  constructor
  · -- Limit as k → 1⁺
    have hev : (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) =ᶠ[𝓝[>] 1]
        fun k =>
          (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) *
          ((Real.sqrt 2 + u k / v k) / (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) + 1 / (k + 1)) *
          Real.sqrt ((Real.sqrt 2 + u k / v k) / (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) + 1 / (k + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with k (hk : 1 < k)
      have hk2 : 0 < k ^ 2 - 1 := by nlinarith
      have h2k2 : 0 < 2 * k ^ 2 - 1 := by nlinarith
      have hu_pos : 0 < u k := Real.sqrt_pos.mpr hk2
      have hv_pos : 0 < v k := Real.sqrt_pos.mpr h2k2
      have hu_sq : (u k) ^ 2 = k ^ 2 - 1 := Real.sq_sqrt hk2.le
      have hden_pos : 0 < Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3 := by positivity
      have hrad_sub : radius k - 1 =
          (u k) ^ 2 * ((Real.sqrt 2 + u k / v k) / (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) + 1 / (k + 1)) := by
        have h1 : radius k - 1 = (radius k - k) + (k - 1) := by ring
        rw [h1]
        have h2 : radius k - k =
            (u k) ^ 2 * ((Real.sqrt 2 + u k / v k) / (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3))) := by
          unfold radius
          rw [add_sub_cancel_right]
          field_simp [hu_pos.ne', hv_pos.ne', hden_pos.ne', (show k ≠ 0 by linarith)]
        have h3 : k - 1 = (u k) ^ 2 * (1 / (k + 1)) := by
          rw [hu_sq]
          have hk1 : k + 1 ≠ 0 := by linarith
          field_simp [hk1]
          ring
        rw [h2, h3]
        ring
      have hval_fac : value k = (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) / (u k) ^ 3 := by
        rw [hval_eq k hk]
        field_simp [hu_pos.ne', hv_pos.ne']
      have hfac_pos : 0 ≤ (Real.sqrt 2 + u k / v k) / (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) + 1 / (k + 1) := by
        positivity
      rw [hval_fac, hrad_sub, Real.sqrt_mul (sq_nonneg (u k)), Real.sqrt_sq hu_pos.le]
      field_simp [hu_pos.ne']
    rw [tendsto_congr' hev]
    have hu_t : Tendsto (fun k => u k) (𝓝[>] 1) (𝓝 0) := by
      have h1 : Tendsto (fun k : ℝ => k ^ 2 - 1) (𝓝[>] 1) (𝓝 (1 ^ 2 - 1)) :=
        ((continuous_id.pow 2).sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 := h1.sqrt
      have hval : Real.sqrt ((1 : ℝ) ^ 2 - 1) = 0 := by norm_num
      rw [hval] at h2
      exact h2
    have hv_t : Tendsto (fun k => v k) (𝓝[>] 1) (𝓝 1) := by
      have h1 : Tendsto (fun k : ℝ => 2 * k ^ 2 - 1) (𝓝[>] 1) (𝓝 (2 * 1 ^ 2 - 1)) :=
        ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 := h1.sqrt
      have hval : Real.sqrt (2 * (1 : ℝ) ^ 2 - 1) = 1 := by norm_num
      rwa [hval] at h2
    have hk_t : Tendsto (fun k : ℝ => k) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have huv : Tendsto (fun k => u k / v k) (𝓝[>] 1) (𝓝 0) := by
      have h := hu_t.div hv_t one_ne_zero
      rw [zero_div] at h
      exact h
    have huv3 : Tendsto (fun k => (u k) ^ 3 / (v k) ^ 3) (𝓝[>] 1) (𝓝 0) := by
      have h := (hu_t.pow 3).div (hv_t.pow 3) (by norm_num)
      have h0 : (0 : ℝ) ^ 3 / (1 : ℝ) ^ 3 = 0 := by norm_num
      rw [h0] at h
      exact h
    have hnum_t : Tendsto (fun k => Real.sqrt 2 + u k / v k) (𝓝[>] 1) (𝓝 (Real.sqrt 2)) := by
      have h := tendsto_const_nhds (x := Real.sqrt 2).add huv
      rwa [add_zero] at h
    have hden_t : Tendsto (fun k => Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) (𝓝[>] 1) (𝓝 (Real.sqrt 2)) := by
      have h := tendsto_const_nhds (x := Real.sqrt 2).add huv3
      rwa [add_zero] at h
    have hfac1 : Tendsto (fun k => k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) (𝓝[>] 1) (𝓝 (Real.sqrt 2)) := by
      have h := hk_t.mul hden_t
      rwa [one_mul] at h
    have hfac2 : Tendsto (fun k => (Real.sqrt 2 + u k / v k) / (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)) + 1 / (k + 1))
        (𝓝[>] 1) (𝓝 (3 / 2)) := by
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hq1 : Tendsto (fun k => (Real.sqrt 2 + u k / v k) / (k * (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3)))
          (𝓝[>] 1) (𝓝 1) := by
        have h := hnum_t.div hfac1 hsqrt2_ne
        rwa [div_self hsqrt2_ne] at h
      have hq2 : Tendsto (fun k : ℝ => 1 / (k + 1)) (𝓝[>] 1) (𝓝 (1 / 2)) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div (hk_t.add tendsto_const_nhds) (by norm_num : (1 : ℝ) + 1 ≠ 0)
        have hval : (1 : ℝ) / ((1 : ℝ) + 1) = 1 / 2 := by norm_num
        rwa [hval] at h
      have hsum := hq1.add hq2
      have hval : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rwa [hval] at hsum
    exact (hfac1.mul hfac2).mul hfac2.sqrt
  · -- Limit as k → ∞
    have hev : (fun k => value k * (radius k) ^ 2) =ᶠ[atTop]
        fun k =>
          (Real.sqrt 2 / (Real.sqrt (1 - k⁻¹ ^ 2)) ^ 3 + 1 / (Real.sqrt (2 - k⁻¹ ^ 2)) ^ 3) *
          ((Real.sqrt 2 / Real.sqrt (1 - k⁻¹ ^ 2) + 1 / Real.sqrt (2 - k⁻¹ ^ 2)) /
            (Real.sqrt 2 / (Real.sqrt (1 - k⁻¹ ^ 2)) ^ 3 + 1 / (Real.sqrt (2 - k⁻¹ ^ 2)) ^ 3) + 1) ^ 2 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with k (hk : 1 < k)
      have hk_pos : 0 < k := by linarith
      have hk2 : 0 < k ^ 2 - 1 := by nlinarith
      have h2k2 : 0 < 2 * k ^ 2 - 1 := by nlinarith
      have hu_fac : u k = k * Real.sqrt (1 - k⁻¹ ^ 2) := by
        unfold u
        have h1 : k ^ 2 - 1 = k ^ 2 * (1 - k⁻¹ ^ 2) := by field_simp [hk_pos.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk_pos.le]
      have hv_fac : v k = k * Real.sqrt (2 - k⁻¹ ^ 2) := by
        unfold v
        have h1 : 2 * k ^ 2 - 1 = k ^ 2 * (2 - k⁻¹ ^ 2) := by field_simp [hk_pos.ne']
        rw [h1, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk_pos.le]
      have h1k : 0 < 1 - k⁻¹ ^ 2 := by
        have : k⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
        nlinarith [inv_pos.mpr hk_pos]
      have h2k : 0 < 2 - k⁻¹ ^ 2 := by linarith
      have hs1_pos : 0 < Real.sqrt (1 - k⁻¹ ^ 2) := Real.sqrt_pos.mpr h1k
      have hs2_pos : 0 < Real.sqrt (2 - k⁻¹ ^ 2) := Real.sqrt_pos.mpr h2k
      have hval_k : value k = (Real.sqrt 2 / (Real.sqrt (1 - k⁻¹ ^ 2)) ^ 3 +
          1 / (Real.sqrt (2 - k⁻¹ ^ 2)) ^ 3) / k ^ 2 := by
        rw [hval_eq k hk, hu_fac, hv_fac]
        field_simp [hk_pos.ne', hs1_pos.ne', hs2_pos.ne']
      have hrad_k : radius k = k * ((Real.sqrt 2 / Real.sqrt (1 - k⁻¹ ^ 2) + 1 / Real.sqrt (2 - k⁻¹ ^ 2)) /
          (Real.sqrt 2 / (Real.sqrt (1 - k⁻¹ ^ 2)) ^ 3 + 1 / (Real.sqrt (2 - k⁻¹ ^ 2)) ^ 3) + 1) := by
        unfold radius
        rw [hu_fac, hv_fac]
        have hden1 : 0 < Real.sqrt 2 / (Real.sqrt (1 - k⁻¹ ^ 2)) ^ 3 + 1 / (Real.sqrt (2 - k⁻¹ ^ 2)) ^ 3 := by
          positivity
        have hden2 : 0 < Real.sqrt 2 / (k * Real.sqrt (1 - k⁻¹ ^ 2)) ^ 3 + 1 / (k * Real.sqrt (2 - k⁻¹ ^ 2)) ^ 3 := by
          positivity
        field_simp [hk_pos.ne', hs1_pos.ne', hs2_pos.ne', hden1.ne', hden2.ne']
      rw [hval_k, hrad_k]
      field_simp [hk_pos.ne']
    rw [tendsto_congr' hev]
    have hinv2 : Tendsto (fun k : ℝ => k⁻¹ ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
      rw [zero_pow (by norm_num)] at h
      exact h
    have hs1 : Tendsto (fun k : ℝ => Real.sqrt (1 - k⁻¹ ^ 2)) atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv2).sqrt
      rw [sub_zero, Real.sqrt_one] at h
      exact h
    have hs2 : Tendsto (fun k : ℝ => Real.sqrt (2 - k⁻¹ ^ 2)) atTop (𝓝 (Real.sqrt 2)) := by
      have h := ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv2).sqrt
      rw [sub_zero] at h
      exact h
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hA : Tendsto (fun k : ℝ => Real.sqrt 2 / Real.sqrt (1 - k⁻¹ ^ 2) + 1 / Real.sqrt (2 - k⁻¹ ^ 2))
        atTop (𝓝 (Real.sqrt 2 / 1 + 1 / Real.sqrt 2)) :=
      (tendsto_const_nhds.div hs1 one_ne_zero).add (tendsto_const_nhds.div hs2 hsqrt2_ne)
    have hB : Tendsto (fun k : ℝ => Real.sqrt 2 / (Real.sqrt (1 - k⁻¹ ^ 2)) ^ 3 + 1 / (Real.sqrt (2 - k⁻¹ ^ 2)) ^ 3)
        atTop (𝓝 (Real.sqrt 2 / 1 ^ 3 + 1 / (Real.sqrt 2) ^ 3)) :=
      (tendsto_const_nhds.div (hs1.pow 3) (by norm_num)).add
        (tendsto_const_nhds.div (hs2.pow 3) (pow_ne_zero 3 hsqrt2_ne))
    have hB_lim_ne : Real.sqrt 2 / 1 ^ 3 + 1 / (Real.sqrt 2) ^ 3 ≠ 0 := by positivity
    have hprod := hB.mul (((hA.div hB hB_lim_ne).add (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
    have hval_lim : (Real.sqrt 2 / 1 ^ 3 + 1 / (Real.sqrt 2) ^ 3) *
        ((Real.sqrt 2 / 1 + 1 / Real.sqrt 2) / (Real.sqrt 2 / 1 ^ 3 + 1 / (Real.sqrt 2) ^ 3) + 1) ^ 2 =
        121 / (10 * Real.sqrt 2) := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq4 : (Real.sqrt 2) ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]; norm_num
      field_simp [hsqrt2_ne, hB_lim_ne]
      rw [hsq4, hsq]
      norm_num
    rwa [hval_lim] at hprod

end OMA.P_mo_62582

theorem OMA.solution : type_of% @OMA.S_mo_62582.main :=
  OMA.P_mo_62582.solution
