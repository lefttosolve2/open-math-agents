import OMAStatements.S_mse_4736097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4736097.main := by
  rintro s L hL h ⟨M, hM⟩
  have h0 : Filter.Tendsto (fun n : ℕ => s n / n) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat M)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    have := hM n
    gcongr
  exact hL (tendsto_nhds_unique h h0)
