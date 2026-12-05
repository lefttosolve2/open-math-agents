import OMAStatements.S_mo_433664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hcont : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by
    fun_prop
  have h0 : Filter.Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
    (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Real.pi * Real.sqrt (t * (1 - t)) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos ht.1 (by linarith [ht.2])))
  have h1 : Filter.Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩
  have h2 := tendsto_inv_nhdsGT_zero.comp h1
  simp only [one_div]
  exact h2
