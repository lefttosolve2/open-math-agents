import OMAStatements.S_mo_401631
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  dsimp
  let v : ℝ → ℝ := fun x => 1/(1 + if 0 < Real.sin x then 1 else 0)
  have hv0 : v 0 = 1 := by simp [v]
  have hlim : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    norm_num [v, hs]
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hv0, hlim, ?_⟩
  intro hc
  have hc' : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have he := tendsto_nhds_unique hlim hc'
  rw [hv0] at he
  norm_num at he