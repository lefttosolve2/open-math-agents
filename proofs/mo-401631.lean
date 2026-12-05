import OMAStatements.S_mo_401631
import Mathlib

open Filter Set
open scoped Topology

private lemma sin_right_pos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < Real.sin x := by
  have h : Iio Real.pi ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos)
  filter_upwards [self_mem_nhdsWithin, h] with x hx hx'
  exact Real.sin_pos_of_pos_of_lt_pi hx hx'

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  let v := fun x : ℝ => (1 : ℝ) / (1 + if 0 < Real.sin x then 1 else 0)
  have hz : v 0 = 1 := by norm_num [v]
  have hev : (fun _ : ℝ => (1 / 2 : ℝ)) =ᶠ[𝓝[>] 0] v := by
    filter_upwards [sin_right_pos] with x hx
    norm_num [v, hx]
  have hl : Tendsto v (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := tendsto_const_nhds.congr' hev
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hz, hl, ?_⟩
  change ¬ ContinuousAt v 0
  intro hc
  have ht : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have he := tendsto_nhds_unique ht hl
  rw [hz] at he
  norm_num at he
