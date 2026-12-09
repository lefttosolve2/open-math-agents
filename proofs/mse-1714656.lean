import OMAStatements.S_mse_1714656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1714656.main := by
  intro hs
  have habs : Filter.Tendsto (fun n : ℕ => |(-1 : ℝ) ^ n * n / (n + 2)|) Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.abs
  have e : ∀ n : ℕ, |(-1 : ℝ) ^ n * n / (n + 2)| = 1 - 2 / ((n : ℝ) + 2) := by
    intro n
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < n + 2), eq_sub_iff_add_eq, ← add_div,
      div_self (by positivity)]
  have h1 : Filter.Tendsto (fun n : ℕ => 1 - 2 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  simp_rw [e] at habs
  have := tendsto_nhds_unique habs h1
  norm_num at this
