import OMAStatements.S_mo_433664
open OMA.S_mo_433664
open Filter
open scoped Topology
namespace OMAAux_S_mo_433664
open Filter
open scoped Topology
theorem main_aux :
    Tendsto (fun t : ℝ => 1 / (Real.pi * Real.sqrt (t * (1 - t))))
      (𝓝[>] (0 : ℝ)) atTop  := by
  have h1 : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_mul, Real.sqrt_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      have : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr this)
  refine h1.inv_tendsto_nhdsGT_zero.congr fun t => ?_
  simp [one_div]
end OMAAux_S_mo_433664

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by exact @OMAAux_S_mo_433664.main_aux
