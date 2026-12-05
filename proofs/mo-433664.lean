import OMAStatements.S_mo_433664
import Mathlib

open Topology Filter in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have h1 : Filter.Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have : Filter.Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝 (0 : ℝ))
          (𝓝 (Real.pi * Real.sqrt (0 * (1 - 0)))) := by
        apply Filter.Tendsto.const_mul
        apply Filter.Tendsto.sqrt
        exact ((continuous_id.mul (continuous_const.sub continuous_id)).tendsto 0)
      simp at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr this)
  have := tendsto_inv_nhdsGT_zero.comp h1
  refine this.congr (fun t => ?_)
  simp [Function.comp, one_div]
