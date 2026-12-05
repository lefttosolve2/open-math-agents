import OMAStatements.S_arxiv_2003_13632
import Mathlib

open Filter Topology

namespace OMAHelper

lemma stepA : Tendsto (fun c : ℝ => (Real.exp c - 1) / c) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_exp 0)).mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))
  rw [Real.exp_zero] at h
  refine h.congr fun c => ?_
  rw [slope_def_field, Real.exp_zero, sub_zero]

lemma stepD : Tendsto (fun t : ℝ => Real.arctan t / t) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_arctan 0)
  have h1 : (1 : ℝ) / (1 + 0 ^ 2) = 1 := by norm_num
  rw [h1] at h
  refine h.congr fun t => ?_
  rw [slope_def_field, Real.arctan_zero, sub_zero, sub_zero]

lemma stepB :
    Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1) / Real.sqrt c) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp stepA
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : (0 : ℝ) < c := hc
  have h0 : 0 ≤ Real.exp c - 1 := by linarith [Real.add_one_le_exp c]
  simp only [Function.comp]
  rw [Real.sqrt_div h0]

lemma stepC :
    Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun c : ℝ => Real.sqrt (Real.exp c - 1)) := by fun_prop
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have h1 : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hc'.ne']
    exact (Real.sqrt_pos.2 h1).ne'

end OMAHelper

open OMAHelper in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_13632.main := by
  have hC0 : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c - 1)) (𝓝[>] 0) (𝓝 0) :=
    stepC.mono_right nhdsWithin_le_nhds
  constructor
  · have h := (stepD.comp stepC).mul stepB
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have h1 : 0 < Real.exp c - 1 := by linarith [Real.add_one_lt_exp hc'.ne']
    have hs : Real.sqrt (Real.exp c - 1) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc').ne'
    simp only [Function.comp, OMA.S_arxiv_2003_13632.baseAngle]
    field_simp
  · have hexp : Tendsto (fun c : ℝ => Real.sqrt (Real.exp c)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun c : ℝ => Real.sqrt (Real.exp c)) := by fun_prop
      have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using h
    have h := stepB.mul (hC0.add hexp)
    rw [zero_add, one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc').ne'
    simp only [OMA.S_arxiv_2003_13632.slitLength]
    field_simp
