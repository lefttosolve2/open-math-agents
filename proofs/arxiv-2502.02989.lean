import OMAStatements.S_arxiv_2502_02989
import Mathlib

open Filter Topology Asymptotics

/-- Abstract scaling lemma: nothing about the sausage volume is used beyond the
existence of the limit of `V r / r ^ e` at `0+`. -/
theorem OMA.scaling_aux (V : ℝ → ℝ) (e z M : ℝ) (hz : 0 < z)
    (h : Tendsto (fun r : ℝ => V r / r ^ e) (𝓝[>] 0) (𝓝 M)) :
    (fun r => V (z * r) - z ^ e * V r) =o[𝓝[>] 0] (fun r => r ^ e) := by
  have h1 : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Tendsto (fun r : ℝ => z * r) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun r : ℝ => z * r := by fun_prop
        exact hc.tendsto' 0 0 (by simp)
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have h2 : Tendsto (fun r : ℝ => V (z * r) / (z * r) ^ e) (𝓝[>] 0) (𝓝 M) :=
    h.comp h1
  have h3 : Tendsto
      (fun r : ℝ => z ^ e * (V (z * r) / (z * r) ^ e) - z ^ e * (V r / r ^ e))
      (𝓝[>] 0) (𝓝 0) := by
    have h4 := (h2.const_mul (z ^ e)).sub (h.const_mul (z ^ e))
    simpa using h4
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    have hre : 0 < r ^ e := Real.rpow_pos_of_pos hr' e
    have hze : 0 < z ^ e := Real.rpow_pos_of_pos hz e
    rw [Real.mul_rpow hz.le hr'.le]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with r hr h0
    have hr' : (0 : ℝ) < r := hr
    exact absurd h0 (Real.rpow_pos_of_pos hr' e).ne'

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ h
  exact OMA.scaling_aux _ _ z M hz h
