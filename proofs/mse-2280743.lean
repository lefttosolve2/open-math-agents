import OMAStatements.S_mse_2280743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2280743.main := by
  intro f hf
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds (f 0)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ ht', one_mul]
