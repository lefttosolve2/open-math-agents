import OMAStatements.S_mse_3406170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3406170.main := by
  rintro f ⟨l, hl⟩
  refine ⟨l, hl.comp ?_⟩
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h0 : Filter.Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_ne_zero 2 hx
