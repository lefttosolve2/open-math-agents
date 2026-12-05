import OMAStatements.S_mo_286824

namespace OMA.X_mo_286824

open OMA.S_mo_286824 MeasureTheory Set

theorem left (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : sliceDensity μ = μ := by
  unfold sliceDensity
  have : {y : ℝ | y ∈ Icc 0 1 ∧ ∃ x ∈ Icc (0 : ℝ) 1, x + y = μ} = Icc 0 μ := by
    ext y
    simp only [mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨⟨hy0, _⟩, x, ⟨hx0, _⟩, hxy⟩
      exact ⟨hy0, by linarith⟩
    · rintro ⟨hy0, hyμ⟩
      exact ⟨⟨hy0, by linarith⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [this, Real.volume_real_Icc]
  simp [h0]

theorem right (μ : ℝ) (h1 : 1 ≤ μ) (h2 : μ ≤ 2) : sliceDensity μ = 2 - μ := by
  unfold sliceDensity
  have : {y : ℝ | y ∈ Icc 0 1 ∧ ∃ x ∈ Icc (0 : ℝ) 1, x + y = μ} = Icc (μ - 1) 1 := by
    ext y
    simp only [mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨⟨_, hy1⟩, x, ⟨_, hx1⟩, hxy⟩
      exact ⟨by linarith, hy1⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨⟨by linarith, hy1⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [this, Real.volume_real_Icc]
  rw [max_eq_left (by linarith)]
  ring

end OMA.X_mo_286824

open OMA.S_mo_286824 OMA.X_mo_286824 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_286824.main := by
  refine ⟨fun x y => ?_, fun hd => ?_⟩
  · have := ((hasDerivAt_id x).add_const y)
    simpa using this.deriv
  · obtain ⟨d, hd'⟩ : ∃ d, HasDerivAt sliceDensity d 1 := ⟨_, hd.hasDerivAt⟩
    have hl := hd'.tendsto_slope_zero_left
    have hr := hd'.tendsto_slope_zero_right
    have el : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (sliceDensity (1 + t) - sliceDensity 1) = 1 := by
      have : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [this] with t ht
      rw [left (1 + t) (by linarith [ht.1]) (by linarith [ht.2]), left 1 (by norm_num) le_rfl]
      simp only [smul_eq_mul, add_sub_cancel_left]
      exact inv_mul_cancel₀ ht.2.ne
    have er : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (sliceDensity (1 + t) - sliceDensity 1) = -1 := by
      have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [this] with t ht
      rw [right (1 + t) (by linarith [ht.1]) (by linarith [ht.2]), left 1 (by norm_num) le_rfl]
      simp only [smul_eq_mul]
      rw [show 2 - (1 + t) - 1 = -t by ring, mul_neg, inv_mul_cancel₀ ht.1.ne']
    have d1 : d = 1 := tendsto_nhds_unique (hl.congr' el) tendsto_const_nhds
    have d2 : d = -1 := tendsto_nhds_unique (hr.congr' er) tendsto_const_nhds
    rw [d1] at d2
    norm_num at d2
