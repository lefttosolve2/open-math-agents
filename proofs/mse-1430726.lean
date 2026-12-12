import OMAStatements.S_mse_1430726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1430726.main := by
  intro a h
  have hev : ∀ᶠ n in Filter.atTop, (3 : ℝ) / 2 < a n / n :=
    h.eventually (eventually_gt_nhds (by norm_num))
  have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ) / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' _ ?_ hn
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with n h1 h2
  have hpos : (0 : ℝ) < n := by exact_mod_cast h2
  rw [lt_div_iff₀ hpos] at h1
  linarith
