import OMAStatements.S_mo_62582

open Filter
open scoped Topology

namespace OMA.S_mo_62582

private lemma value_eq {k : ℝ} (hk : 1 < k) :
    value k = k * (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) := by
  have hk0 : 0 < k := by linarith
  have hu2 : 0 < k ^ 2 - 1 := by nlinarith
  have hv2 : 0 < 2 * k ^ 2 - 1 := by nlinarith
  have hu : 0 < u k := Real.sqrt_pos.mpr hu2
  have hv : 0 < v k := Real.sqrt_pos.mpr hv2
  have hnum_pos : 0 < Real.sqrt 2 / u k + 1 / v k := by positivity
  have hden_pos : 0 < Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 := by positivity
  have hsq1 : Real.sqrt (2 / (k ^ 2 - 1)) = Real.sqrt 2 / u k := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), u]
  have hsq2 : Real.sqrt (1 / (2 * k ^ 2 - 1)) = 1 / v k := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, v]
  dsimp only [value, radius]
  rw [add_sub_cancel_right, hsq1, hsq2]
  field_simp [hk0.ne', hnum_pos.ne', hden_pos.ne']

private lemma tendsto_one :
    Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) := by
  have hid : Tendsto (fun k : ℝ => k) (𝓝[>] 1) (𝓝 1) :=
    continuous_id.continuousWithinAt
  have hu_tendsto : Tendsto u (𝓝[>] 1) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ => k ^ 2 - 1) (𝓝[>] 1) (𝓝 0) := by
      have h := (hid.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [show (1 : ℝ) ^ 2 - 1 = 0 by norm_num] at h
    have h := h1.sqrt
    rwa [Real.sqrt_zero] at h
  have hv_tendsto : Tendsto v (𝓝[>] 1) (𝓝 1) := by
    have h1 : Tendsto (fun k : ℝ => 2 * k ^ 2 - 1) (𝓝[>] 1) (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hid.pow 2)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [show (2 : ℝ) * 1 ^ 2 - 1 = 1 by norm_num] at h
    have h := h1.sqrt
    rwa [Real.sqrt_one] at h
  have hrad_ratio : Tendsto (fun k => (radius k - 1) / (k - 1)) (𝓝[>] 1) (𝓝 3) := by
    let g : ℝ → ℝ := fun k =>
      (k + 1) * (Real.sqrt 2 + u k / v k) / ((Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) * k) + 1
    have hg : Tendsto g (𝓝[>] 1) (𝓝 3) := by
      have hkp1 : Tendsto (fun k : ℝ => k + 1) (𝓝[>] 1) (𝓝 2) := by
        have h := hid.add (tendsto_const_nhds (x := (1 : ℝ)))
        rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
      have huv : Tendsto (fun k => u k / v k) (𝓝[>] 1) (𝓝 0) := by
        have h := hu_tendsto.div hv_tendsto one_ne_zero
        rwa [zero_div] at h
      have hu3v3 : Tendsto (fun k => (u k) ^ 3 / (v k) ^ 3) (𝓝[>] 1) (𝓝 0) := by
        have h := (hu_tendsto.pow 3).div (hv_tendsto.pow 3) (by norm_num)
        rwa [show (0 : ℝ) ^ 3 / 1 ^ 3 = 0 by norm_num] at h
      have hnum : Tendsto (fun k => (k + 1) * (Real.sqrt 2 + u k / v k)) (𝓝[>] 1)
          (𝓝 (2 * Real.sqrt 2)) := by
        have h := hkp1.mul ((tendsto_const_nhds (x := Real.sqrt 2)).add huv)
        rwa [add_zero] at h
      have hden : Tendsto (fun k => (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) * k) (𝓝[>] 1)
          (𝓝 (Real.sqrt 2)) := by
        have h := ((tendsto_const_nhds (x := Real.sqrt 2)).add hu3v3).mul hid
        rwa [add_zero, mul_one] at h
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hq := (hnum.div hden hsqrt2_ne).add (tendsto_const_nhds (x := (1 : ℝ)))
      have hlim : 2 * Real.sqrt 2 / Real.sqrt 2 + 1 = 3 := by
        field_simp [hsqrt2_ne]; ring
      rwa [hlim] at hq
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk1 : 1 < k := hk
    have hk0 : 0 < k := by linarith
    have hkm1 : 0 < k - 1 := by linarith
    have hu2 : 0 < k ^ 2 - 1 := by nlinarith
    have hv2 : 0 < 2 * k ^ 2 - 1 := by nlinarith
    have hu : 0 < u k := Real.sqrt_pos.mpr hu2
    have hv : 0 < v k := Real.sqrt_pos.mpr hv2
    have husq : (u k) ^ 2 = k ^ 2 - 1 := Real.sq_sqrt hu2.le
    have hden1 : Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 ≠ 0 := by positivity
    have hden2 : Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3 ≠ 0 := by positivity
    dsimp only [g, radius]
    have hsplit : (Real.sqrt 2 / u k + 1 / v k) / (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) / k + k - 1 =
        (Real.sqrt 2 / u k + 1 / v k) / (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) / k + (k - 1) := by ring
    rw [hsplit, add_div, div_self hkm1.ne']
    congr 1
    have h1 : (Real.sqrt 2 / u k + 1 / v k) / (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) =
        (u k) ^ 2 * (Real.sqrt 2 + u k / v k) / (Real.sqrt 2 + (u k) ^ 3 / (v k) ^ 3) := by
      field_simp [hu.ne', hv.ne', hden1, hden2]
    rw [h1, husq]
    have hfact : k ^ 2 - 1 = (k - 1) * (k + 1) := by ring
    rw [hfact]
    field_simp [hk0.ne', hkm1.ne', hden2]
  have hval_scaled : Tendsto (fun k => value k * (k - 1) * Real.sqrt (k - 1)) (𝓝[>] 1)
      (𝓝 (1 / 2)) := by
    let h : ℝ → ℝ := fun k =>
      k * (Real.sqrt 2 / ((k + 1) * Real.sqrt (k + 1)) +
        (k - 1) * Real.sqrt (k - 1) / (v k) ^ 3)
    have hh : Tendsto h (𝓝[>] 1) (𝓝 (1 / 2)) := by
      have hkp1 : Tendsto (fun k : ℝ => k + 1) (𝓝[>] 1) (𝓝 2) := by
        have h1 := hid.add (tendsto_const_nhds (x := (1 : ℝ)))
        rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h1
      have hkm1 : Tendsto (fun k : ℝ => k - 1) (𝓝[>] 1) (𝓝 0) := by
        have h1 := hid.sub (tendsto_const_nhds (x := (1 : ℝ)))
        rwa [sub_self] at h1
      have ht1 : Tendsto (fun k : ℝ => Real.sqrt 2 / ((k + 1) * Real.sqrt (k + 1))) (𝓝[>] 1)
          (𝓝 (Real.sqrt 2 / (2 * Real.sqrt 2))) :=
        tendsto_const_nhds.div (hkp1.mul hkp1.sqrt) (by positivity)
      have ht2 : Tendsto (fun k : ℝ => (k - 1) * Real.sqrt (k - 1) / (v k) ^ 3) (𝓝[>] 1)
          (𝓝 0) := by
        have h1 := (hkm1.mul hkm1.sqrt).div (hv_tendsto.pow 3) (by norm_num)
        rwa [show (0 : ℝ) * Real.sqrt 0 / 1 ^ 3 = 0 by simp] at h1
      have hprod := hid.mul (ht1.add ht2)
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hlim : 1 * (Real.sqrt 2 / (2 * Real.sqrt 2) + 0) = 1 / 2 := by
        field_simp [hsqrt2_ne]; ring
      rw [hlim] at hprod
      exact hprod
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk1 : 1 < k := hk
    have hkm1 : 0 < k - 1 := by linarith
    have hkp1 : 0 < k + 1 := by linarith
    have hu_eq : u k = Real.sqrt (k - 1) * Real.sqrt (k + 1) := by
      dsimp only [u]
      rw [show k ^ 2 - 1 = (k - 1) * (k + 1) by ring, Real.sqrt_mul hkm1.le]
    have hu3 : (u k) ^ 3 = (k - 1) * Real.sqrt (k - 1) * ((k + 1) * Real.sqrt (k + 1)) := by
      rw [hu_eq, mul_pow]
      have h1 : Real.sqrt (k - 1) ^ 3 = (k - 1) * Real.sqrt (k - 1) := by
        rw [pow_succ, Real.sq_sqrt hkm1.le]
      have h2 : Real.sqrt (k + 1) ^ 3 = (k + 1) * Real.sqrt (k + 1) := by
        rw [pow_succ, Real.sq_sqrt hkp1.le]
      rw [h1, h2]
    rw [value_eq hk1, hu3]
    have ha : (k - 1) * Real.sqrt (k - 1) ≠ 0 := by positivity
    have hb : (k + 1) * Real.sqrt (k + 1) ≠ 0 := by positivity
    have hv : 0 < v k := Real.sqrt_pos.mpr (by nlinarith)
    dsimp only [h]
    field_simp [ha, hb, hv.ne']
  have hprod := (hval_scaled.mul hrad_ratio).mul hrad_ratio.sqrt
  have hlim_eq : (1 / 2 : ℝ) * 3 * Real.sqrt 3 = Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2) := by
    have hsq : Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk1 : 1 < k := hk
  have hkm1 : 0 < k - 1 := by linarith
  have hrad_gt : 1 < radius k := by
    have hu : 0 < u k := Real.sqrt_pos.mpr (by nlinarith)
    have hv : 0 < v k := Real.sqrt_pos.mpr (by nlinarith)
    have hpos : 0 < (Real.sqrt 2 / u k + 1 / v k) / (Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3) / k := by
      positivity
    dsimp only [radius]; linarith
  have hr1 : 0 < radius k - 1 := by linarith
  have hsq : Real.sqrt ((radius k - 1) / (k - 1)) = Real.sqrt (radius k - 1) / Real.sqrt (k - 1) :=
    Real.sqrt_div hr1.le _
  rw [hsq]
  have hsqk : Real.sqrt (k - 1) ≠ 0 := (Real.sqrt_pos.mpr hkm1).ne'
  field_simp [hkm1.ne', hsqk]

private lemma tendsto_atTop :
    Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) := by
  have hinv2 : Tendsto (fun k : ℝ => 1 / k ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have huk : Tendsto (fun k => u k / k) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℝ => Real.sqrt (1 - 1 / k ^ 2)) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv2).sqrt
      simpa using this
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with k hk
    have hk0 : 0 < k := by linarith
    dsimp only [u]
    rw [show 1 - 1 / k ^ 2 = (k ^ 2 - 1) / k ^ 2 by field_simp [hk0.ne'],
      Real.sqrt_div (by nlinarith : 0 ≤ k ^ 2 - 1), Real.sqrt_sq hk0.le]
  have hvk : Tendsto (fun k => v k / k) atTop (𝓝 (Real.sqrt 2)) := by
    have h1 : Tendsto (fun k : ℝ => Real.sqrt (2 - 1 / k ^ 2)) atTop (𝓝 (Real.sqrt 2)) := by
      have := ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv2).sqrt
      simpa using this
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with k hk
    have hk0 : 0 < k := by linarith
    dsimp only [v]
    rw [show 2 - 1 / k ^ 2 = (2 * k ^ 2 - 1) / k ^ 2 by field_simp [hk0.ne'],
      Real.sqrt_div (by nlinarith : 0 ≤ 2 * k ^ 2 - 1), Real.sqrt_sq hk0.le]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnum : Tendsto (fun k => Real.sqrt 2 / (u k / k) + 1 / (v k / k)) atTop
      (𝓝 (Real.sqrt 2 / 1 + 1 / Real.sqrt 2)) :=
    (tendsto_const_nhds.div huk one_ne_zero).add (tendsto_const_nhds.div hvk hsqrt2_ne)
  have hden : Tendsto (fun k => Real.sqrt 2 / (u k / k) ^ 3 + 1 / (v k / k) ^ 3) atTop
      (𝓝 (Real.sqrt 2 / 1 ^ 3 + 1 / (Real.sqrt 2) ^ 3)) :=
    (tendsto_const_nhds.div (huk.pow 3) (by norm_num)).add
      (tendsto_const_nhds.div (hvk.pow 3) (pow_ne_zero 3 hsqrt2_ne))
  have hden_lim : Real.sqrt 2 / 1 ^ 3 + 1 / (Real.sqrt 2) ^ 3 = 5 / (2 * Real.sqrt 2) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
    rw [h3]
    field_simp [hsqrt2_ne]
    nlinarith [hsq]
  have hnum_lim : Real.sqrt 2 / 1 + 1 / Real.sqrt 2 = 3 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt2_ne]
    linarith
  rw [hnum_lim] at hnum
  rw [hden_lim] at hden
  have hradk : Tendsto (fun k => radius k / k) atTop (𝓝 (11 / 5)) := by
    have h1 := (hnum.div hden (by positivity)).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hlim : (3 / Real.sqrt 2) / (5 / (2 * Real.sqrt 2)) + 1 = 11 / 5 := by
      field_simp [hsqrt2_ne]; ring
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with k hk
    have hk0 : 0 < k := by linarith
    have hu : 0 < u k := Real.sqrt_pos.mpr (by nlinarith)
    have hv : 0 < v k := Real.sqrt_pos.mpr (by nlinarith)
    have hden1 : Real.sqrt 2 / (u k) ^ 3 + 1 / (v k) ^ 3 ≠ 0 := by positivity
    have hden2 : Real.sqrt 2 / (u k / k) ^ 3 + 1 / (v k / k) ^ 3 ≠ 0 := by positivity
    dsimp only [Pi.div_apply, radius]
    field_simp [hk0.ne', hu.ne', hv.ne', hden1, hden2]
  have hvalk : Tendsto (fun k => value k * k ^ 2) atTop (𝓝 (5 / (2 * Real.sqrt 2))) := by
    refine hden.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with k hk
    have hk0 : 0 < k := by linarith
    have hu : 0 < u k := Real.sqrt_pos.mpr (by nlinarith)
    have hv : 0 < v k := Real.sqrt_pos.mpr (by nlinarith)
    rw [value_eq hk]
    field_simp [hk0.ne', hu.ne', hv.ne']
  have hprod := hvalk.mul (hradk.pow 2)
  have hlim : 5 / (2 * Real.sqrt 2) * (11 / 5 : ℝ) ^ 2 = 121 / (10 * Real.sqrt 2) := by
    field_simp [hsqrt2_ne]; ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with k hk
  have hk0 : 0 < k := by linarith
  field_simp [hk0.ne']

private lemma solution_proof :
    Tendsto (fun k => value k * (radius k - 1) * Real.sqrt (radius k - 1)) (𝓝[>] 1)
      (𝓝 (Real.sqrt 2 * (3 / 2) * Real.sqrt (3 / 2))) ∧
    Tendsto (fun k => value k * (radius k) ^ 2) atTop (𝓝 (121 / (10 * Real.sqrt 2))) :=
  ⟨tendsto_one, tendsto_atTop⟩

end OMA.S_mo_62582

theorem OMA.solution : type_of% @OMA.S_mo_62582.main :=
  OMA.S_mo_62582.solution_proof
