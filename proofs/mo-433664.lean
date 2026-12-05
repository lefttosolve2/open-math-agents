import OMAStatements.S_mo_433664
import Mathlib

open Filter
open scoped Topology

private lemma denominator_limit : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
    simpa using ((hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht h1
    exact mul_pos Real.pi_pos (Real.sqrt_pos.2 (mul_pos ht (sub_pos.2 h1)))

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp denominator_limit
