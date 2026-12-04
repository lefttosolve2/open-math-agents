import OMAStatements.S_mo_433664

namespace OMA.P_mo_433664

open OMA.S_mo_433664 Filter Topology

theorem solution :
    Tendsto (fun t : ℝ => 1 / (Real.pi * Real.sqrt (t * (1 - t))))
      (𝓝[>] (0 : ℝ)) atTop := by
  have hden : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
      have h0 : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝 0) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos ht.1 (by linarith [ht.2])))
  exact (tendsto_inv_nhdsGT_zero.comp hden).congr fun t => by simp [one_div]

end OMA.P_mo_433664

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := OMA.P_mo_433664.solution
