import OMAStatements.S_mse_3485812
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3485812.main := by
  intro a b ha0 ha hb
  have hg : Filter.Tendsto (fun n => (1 / 2 : ℝ) ^ b n) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atTop_of_base_lt_one (1 / 2) (by norm_num) (by norm_num)).comp hb
  have e1 : ∀ᶠ n in Filter.atTop, a n ≤ 1 / 2 := ha.eventually (ge_mem_nhds (by norm_num))
  have e2 : ∀ᶠ n in Filter.atTop, 1 ≤ b n := hb.eventually (Filter.eventually_ge_atTop 1)
  refine squeeze_zero' (Filter.Eventually.of_forall (fun n => Real.rpow_nonneg (ha0 n) _)) ?_ hg
  filter_upwards [e1, e2] with n h1 h2
  exact Real.rpow_le_rpow (ha0 n) h1 (by linarith)
