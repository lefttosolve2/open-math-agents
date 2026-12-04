import OMAStatements.S_mo_85904

namespace OMA.P_mo_85904

open OMA.S_mo_85904 Set Filter Topology

theorem disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro h
  obtain ⟨s, y, hs_open, h0s, hy0, hdy0, hsol⟩ :=
    h 0 le_rfl zero_le_one (fun _ => 1) id
      ⟨0, LipschitzWith.const 1⟩ ⟨1, LipschitzWith.id⟩ 0 0 1
  -- Since IsOpen s and 0 ∈ s, pick δ₁ > 0 with Icc (-δ₁) δ₁ ⊆ s
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.isOpen_iff.mp hs_open 0 h0s
  -- Since y 0 = 0 and deriv y 0 = 1, y t < 0 for small t < 0 and y t > 0 for small t > 0
  have hhasderiv : HasDerivAt y 1 0 := by
    rw [← hdy0]
    exact (hsol 0 h0s).1.hasDerivAt
  have hslope : Tendsto (fun t : ℝ => (y t - y 0) / t) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hhasderiv
    refine h1.congr fun t => ?_
    simp [slope_def_field]
  have hev : ∀ᶠ t in 𝓝[≠] 0, (1 / 2 : ℝ) < (y t - y 0) / t :=
    hslope.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hev
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  have hsub : Icc (-δ) δ ⊆ s := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have h1 : δ ≤ δ₁ / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hy_neg : y (-δ) < 0 := by
    have hdist : dist (-δ) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
      have : δ ≤ δ₂ / 2 := min_le_right _ _
      linarith
    have hgt : (1 / 2 : ℝ) < (y (-δ) - y 0) / (-δ) := hδ₂ hdist (neg_ne_zero.mpr hδ_pos.ne')
    rw [hy0, sub_zero, div_neg, lt_neg] at hgt
    have : y (-δ) < -(1 / 2) * δ := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hy_pos : 0 < y δ := by
    have hdist : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have : δ ≤ δ₂ / 2 := min_le_right _ _
      linarith
    have hgt : (1 / 2 : ℝ) < (y δ - y 0) / δ := hδ₂ hdist hδ_pos.ne'
    rw [hy0, sub_zero] at hgt
    have : 1 / 2 * δ < y δ := (lt_div_iff₀ hδ_pos).mp hgt
    linarith
  let f' : ℝ → ℝ := fun t => 1 * heaviside 0 (y t)
  have hderiv_on : ∀ t ∈ Icc (-δ) δ, HasDerivWithinAt (deriv y) (f' t) (Icc (-δ) δ) t := by
    intro t ht
    exact (hsol t (hsub ht)).2.hasDerivWithinAt
  have hfa : f' (-δ) < (1 / 2 : ℝ) := by
    simp only [f', one_mul, heaviside, if_pos hy_neg]
    norm_num
  have hfb : (1 / 2 : ℝ) < f' δ := by
    simp only [f', one_mul, heaviside, if_neg (not_lt_of_gt hy_pos), if_pos hy_pos]
    norm_num
  have hdarb := exists_hasDerivWithinAt_eq_of_gt_of_lt (by linarith : -δ ≤ δ) hderiv_on hfa hfb
  obtain ⟨t, _, ht⟩ := hdarb
  dsimp only [f', heaviside] at ht
  split_ifs at ht <;> norm_num at ht

end OMA.P_mo_85904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) :=
  OMA.P_mo_85904.disproof
