import OMAStatements.S_mo_85904

open OMA.S_mo_85904 Set Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro H
  obtain ⟨s,y,hs,h₀,hy,hv,he⟩ := H 0 le_rfl zero_le_one (fun _ => 1) id
    ⟨0, LipschitzWith.const 1⟩ ⟨1, LipschitzWith.id⟩ 0 0 1
  have hd : HasDerivAt y 1 0 := hv ▸ (he 0 h₀).1.hasDerivAt
  have ha : HasDerivAt (deriv y) 0 0 := by simpa [heaviside, hy] using (he 0 h₀).2
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < y u := by
    have ht := hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [ht, self_mem_nhdsWithin] with u hu hu'
    have hmul : 0 < u⁻¹ * y u := by simpa [hy] using hu
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (show 0 < u from hu'))).mp hmul
  have hsn : s ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds h₀)
  have hlim : Tendsto (deriv (deriv y)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hsn,hpos] with u hu hpu
    simpa [heaviside, hpu, not_lt.mpr hpu.le] using (he u hu).2.deriv.symm
  have hright := hasDerivWithinAt_Ici_of_tendsto_deriv
    (show DifferentiableOn ℝ (deriv y) s from fun u hu => (he u hu).2.differentiableAt.differentiableWithinAt)
    ha.continuousAt.continuousWithinAt hsn hlim
  have hh := (hright.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (ha.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
  norm_num at hh
