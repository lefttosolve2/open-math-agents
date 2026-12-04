import OMAStatements.S_arxiv_2003_13632
import Mathlib

namespace OMA.S_arxiv_2003_13632

open Filter
open scoped Topology

theorem L1 : Filter.Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[>] 0) (𝓝 1) := by
  have := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at this
  refine this.congr' (Filter.Eventually.of_forall fun c => ?_)
  show _ = _ / _
  rw [div_eq_inv_mul]

theorem L2 : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
  have := (Real.continuous_sqrt.tendsto 1).comp L1
  rw [Real.sqrt_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  simp only [Function.comp_apply]
  rw [Real.sqrt_div' _ (le_of_lt hc)]

theorem L3 : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝 0) (𝓝 (Real.sqrt (Real.exp 0 - 1))) :=
      ((Real.continuous_sqrt.comp (Real.continuous_exp.sub continuous_const)).tendsto 0)
    rw [Real.exp_zero, sub_self, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with c hc
    apply Real.sqrt_pos.2
    have := Real.add_one_lt_exp (ne_of_gt hc)
    simp only [Set.mem_Ioi] at hc ⊢
    linarith

theorem L4 : Filter.Tendsto (fun u : ℝ => Real.arctan u / u) (𝓝[>] 0) (𝓝 1) := by
  have := (Real.hasDerivAt_arctan 0).tendsto_slope_zero_right
  simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul] at this
  norm_num at this
  refine this.congr' (Filter.Eventually.of_forall fun c => ?_)
  show _ = _ / _
  rw [div_eq_inv_mul]

theorem mainP :
    Tendsto (fun c : ℝ => baseAngle c / (2 * Real.sqrt c)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun c : ℝ => slitLength c / (2 * Real.sqrt c)) (𝓝[>] 0) (𝓝 1) := by
  constructor
  · have := (L4.comp L3).mul L2
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hu : 0 < Real.sqrt (Real.exp c - 1) := by
      apply Real.sqrt_pos.2
      have := Real.add_one_lt_exp (ne_of_gt hc)
      simp only [Set.mem_Ioi] at hc
      linarith
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    simp only [Function.comp_apply, baseAngle]
    field_simp
  · have h0 : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) + Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Filter.Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
        have := (Real.continuous_sqrt.comp Real.continuous_exp).tendsto 0
        simp only [Function.comp_apply, Real.exp_zero, Real.sqrt_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := (tendsto_nhdsWithin_iff.1 L3).1
      simpa using this.add h1
    have := L2.mul h0
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    simp only [slitLength]
    field_simp

end OMA.S_arxiv_2003_13632

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main :=
  OMA.S_arxiv_2003_13632.mainP
