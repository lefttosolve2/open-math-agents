import OMAStatements.S_arxiv_2003_13632

open OMA.S_arxiv_2003_13632 Filter Topology

namespace OMA.X_arxiv_2003_13632

noncomputable def u (c : ℝ) : ℝ := Real.sqrt (Real.exp c - 1)

theorem expq : Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at h
  have h2 := h.mono_left (nhdsWithin_mono _ (fun x (hx : 0 < x) => ne_of_gt hx))
  refine h2.congr' (Eventually.of_forall fun c => ?_)
  simp [div_eq_inv_mul]

theorem uq : Tendsto (fun c : ℝ => u c / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp expq
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  simp only [Function.comp, u]
  rw [Real.sqrt_div' _ (le_of_lt hc)]

theorem u0 : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Continuous u := by unfold u; fun_prop
    have h := this.tendsto 0
    simp [u] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    have := Real.add_one_lt_exp (ne_of_gt hc)
    linarith

theorem atq : Tendsto (fun t : ℝ => Real.arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_arctan 0).tendsto_slope_zero
  simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul] at h
  norm_num at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  simp [div_eq_inv_mul]

end OMA.X_arxiv_2003_13632

open OMA.X_arxiv_2003_13632 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  constructor
  · have h := (atq.comp u0).mul uq
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    have hu : u c ≠ 0 := by
      unfold u; apply ne_of_gt; apply Real.sqrt_pos.mpr
      have := Real.add_one_lt_exp (ne_of_gt hc); linarith
    have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    simp only [Function.comp, baseAngle]
    rw [← u]
    field_simp
  · have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := u0.mono_right nhdsWithin_le_nhds
    have he : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous (fun c : ℝ => Real.sqrt (Real.exp c)) := by fun_prop
      have h := this.tendsto 0
      simp only [Real.exp_zero, Real.sqrt_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h := uq.mul (hu.add he)
    rw [zero_add, mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    simp only [slitLength]
    rw [← u]
    field_simp
