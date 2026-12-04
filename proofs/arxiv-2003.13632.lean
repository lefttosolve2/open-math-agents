import OMAStatements.S_arxiv_2003_13632

namespace OMA.P_arxiv_2003_13632

open OMA.S_arxiv_2003_13632 Filter
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  -- Step 1: (exp c - 1) / c → 1 as c → 0⁺!
  have hexp_ratio : Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have h1 : Tendsto (slope Real.exp 0) (𝓝[>] 0) (𝓝 1) :=
      hd.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    refine h1.congr fun c => ?_
    simp [slope_def_field]
  -- Step 2: √(exp c - 1) / √c → 1 as c → 0⁺!
  have hsqrt_ratio : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun c : ℝ => Real.sqrt ((Real.exp c - 1) / c)) (𝓝[>] 0) (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp hexp_ratio
    rw [Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hpos : 0 < Real.exp c - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hc)
    exact Real.sqrt_div hpos.le c
  -- Step 3: √(exp c - 1) → 0⁺ as c → 0⁺!
  have hsqrt_zero : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝 0) (𝓝 (Real.sqrt (Real.exp 0 - 1))) :=
        (Real.continuous_sqrt.comp (Real.continuous_exp.sub continuous_const)).tendsto 0
      simp only [Real.exp_zero, sub_self, Real.sqrt_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc))
  -- Step 4: arctan u / u → 1 as u → 0⁺!
  have harctan_ratio : Tendsto (fun u : ℝ => Real.arctan u / u) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt Real.arctan 1 0 := by simpa using Real.hasDerivAt_arctan 0
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have h1 : Tendsto (slope Real.arctan 0) (𝓝[>] 0) (𝓝 1) :=
      hd.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
    refine h1.congr fun u => ?_
    simp [slope_def_field]
  constructor
  · -- baseAngle c / (2 * √c) = (arctan (√(exp c - 1)) / √(exp c - 1)) * (√(exp c - 1) / √c) → 1 * 1 = 1!
    have hprod : Tendsto
        (fun c : ℝ => (Real.arctan (Real.sqrt (Real.exp c - 1)) / Real.sqrt (Real.exp c - 1)) *
          (Real.sqrt (Real.exp c - 1) / Real.sqrt c)) (𝓝[>] 0) (𝓝 (1 * 1)) :=
      (harctan_ratio.comp hsqrt_zero).mul hsqrt_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hu_ne : Real.sqrt (Real.exp c - 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc))).ne'
    have hc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    unfold baseAngle
    field_simp [hu_ne, hc_ne]
  · -- slitLength c / (2 * √c) = (√(exp c - 1) / √c) * (√(exp c - 1) + √(exp c)) → 1 * (0 + 1) = 1!
    have hexp_sqrt : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (𝓝 0) (𝓝 (Real.sqrt (Real.exp 0))) :=
        (Real.continuous_sqrt.comp Real.continuous_exp).tendsto 0
      simp only [Real.exp_zero, Real.sqrt_one] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hsum : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) + Real.sqrt (Real.exp c))
        (𝓝[>] 0) (𝓝 (0 + 1)) :=
      (hsqrt_zero.mono_right nhdsWithin_le_nhds).add hexp_sqrt
    have hprod := hsqrt_ratio.mul hsum
    rw [zero_add, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    unfold slitLength
    field_simp [hc_ne]

end OMA.P_arxiv_2003_13632

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main :=
  OMA.P_arxiv_2003_13632.solution
