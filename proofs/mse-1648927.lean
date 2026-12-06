import OMAStatements.S_mse_1648927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1648927.main := by
  have hden : Filter.Tendsto (fun x : ℝ => x ^ 2 + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x => by change x ≤ x ^ 2 + 1; nlinarith [sq_nonneg (x - 1)]) Filter.tendsto_id
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hden
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at h3
  refine h3.congr (fun x => ?_)
  have hne : x ^ 2 + 1 ≠ 0 := by positivity
  rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
  ring
