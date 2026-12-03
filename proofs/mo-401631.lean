import OMAStatements.S_mo_401631
import Mathlib

open Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), v x = 1/2 := by
    have : Ioo (0:ℝ) Real.pi ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT Real.pi_pos
    filter_upwards [this] with x hx
    have := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    simp only [v, if_pos this]; norm_num
  have hv0 : v 0 = 1 := by simp [v]
  have hT : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) :=
    tendsto_const_nhds.congr' (hev.mono fun x hx => hx.symm)
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hv0, hT, ?_⟩
  intro hc
  have h1 : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique h1 hT
  rw [hv0] at this; norm_num at this

