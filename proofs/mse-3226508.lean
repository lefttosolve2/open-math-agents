import OMAStatements.S_mse_3226508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3226508.main := by
  intro f hf h
  have key : ∀ y : ℝ, f y = f 0 := by
    intro y
    have e : ∀ s ∈ Set.Ioo (0 : ℝ) 1, f (s * y) = f y := by
      intro s hs
      have hl : Real.log s < 0 := Real.log_neg hs.1 hs.2
      have h1 := h (s * y) (-Real.log s) (by linarith)
      rw [h1, ← mul_assoc, Real.exp_neg, Real.exp_log hs.1, inv_mul_cancel₀ hs.1.ne', one_mul]
    have hc : Continuous (fun s : ℝ => f (s * y)) := hf.comp (continuous_id.mul continuous_const)
    have h0 : Filter.Tendsto (fun s : ℝ => f (s * y)) (nhds 0) (nhds (f 0)) := by
      convert hc.tendsto 0 using 2 <;> simp
    have ht : Filter.Tendsto (fun s : ℝ => f (s * y)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (f 0)) :=
      h0.mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun s : ℝ => f (s * y)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (f y)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (e s hs).symm
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      first
        | exact left_nhdsWithin_Ioo_neBot zero_lt_one
        | infer_instance
    exact tendsto_nhds_unique ht2 ht
  intro x y
  rw [key x, key y]
