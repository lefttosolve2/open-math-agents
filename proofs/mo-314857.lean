import OMAStatements.S_mo_314857
import Mathlib

open Filter Topology

open OMA.S_mo_314857 in
theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu hhom x
  have h0 : u 0 = 0 := by
    have := hhom 2 (by norm_num) 0
    rw [smul_zero] at this
    have h2 : (1 - (2 : ℝ)⁻¹) • u 0 = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  -- u x = c • u (c • x) for every c > 0, and the right side tends to 0 as c tends to 0
  have hrep : ∀ c : ℝ, 0 < c → u x = c • u (c • x) := by
    intro c hc
    rw [hhom c hc x, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hlim : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] 0) (𝓝 ((0 : ℝ) • u 0)) := by
    have h1 : Tendsto (fun c : ℝ => c • x) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun c : ℝ => c • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun c : ℝ => u (c • x)) (𝓝[>] 0) (𝓝 (u 0)) := hu.tendsto.comp h1
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).smul h2
  rw [zero_smul] at hlim
  have hconst : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] 0) (𝓝 (u x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hrep c hc
  exact tendsto_nhds_unique hconst hlim
