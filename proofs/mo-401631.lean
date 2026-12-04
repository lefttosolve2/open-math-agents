import OMAStatements.S_mo_401631

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  let v : ℝ → ℝ := fun x => 1/(1 + if 0 < Real.sin x then 1 else 0)
  change LipschitzWith 1 Real.sin ∧ (∀ x, |Real.sin x| ≤ 1) ∧ v 0 = 1 ∧
    Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) ∧ ¬ ContinuousAt v 0
  have hzero : v 0 = 1 := by simp [v]
  have he : v =ᶠ[𝓝[>] (0:ℝ)] fun _ => (1/2:ℝ) := by
    have hsmall : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x < Real.pi :=
      nhdsWithin_le_nhds (eventually_lt_nhds Real.pi_pos)
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hx hxπ
    norm_num [v, Real.sin_pos_of_pos_of_lt_pi (show 0 < x from hx) hxπ]
  have ht : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) :=
    tendsto_const_nhds.congr' he.symm
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hzero, ht, ?_⟩
  intro hc
  have hh : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [← hzero]
    exact hc.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hh ht
  norm_num at this
