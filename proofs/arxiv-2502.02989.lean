import OMAStatements.S_arxiv_2502_02989
import Mathlib

open Filter Set Asymptotics
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ hdn hz _ hlim
  set V := OMA.S_arxiv_2502_02989.sausageVolume Ω
  set α : ℝ := (n : ℝ) - d with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  have hmap : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun r : ℝ => z * r) (𝓝 0) (𝓝 (z * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have h1 : Tendsto (fun r => V (z * r) / (z * r) ^ α) (𝓝[>] 0) (𝓝 M) := hlim.comp hmap
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have h2 : Tendsto (fun r => (V (z * r) - z ^ α * V r) / r ^ α) (𝓝[>] 0)
      (𝓝 (z ^ α * M - z ^ α * M)) := by
    have := (h1.const_mul (z ^ α)).sub (hlim.const_mul (z ^ α))
    refine this.congr' ?_
    filter_upwards [hpos] with r hr
    have hr' : 0 < r ^ α := Real.rpow_pos_of_pos hr α
    have hz' : 0 < z ^ α := Real.rpow_pos_of_pos hz α
    rw [Real.mul_rpow hz.le hr.le]
    field_simp
  rw [sub_self] at h2
  rw [isLittleO_iff_tendsto']
  · exact h2
  · filter_upwards [hpos] with r hr h0
    exact absurd h0 (Real.rpow_pos_of_pos hr α).ne'
