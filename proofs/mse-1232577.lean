import OMAStatements.S_mse_1232577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1232577.main := by
  intro f hf
  have hx : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 {0}ᶜ) (nhds 0) := Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := hf.mul hx
  rw [zero_mul] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx0
  have hx1 : x ≠ 0 := hx0
  first
  | exact div_mul_cancel₀ (f x) hx1
  | field_simp
