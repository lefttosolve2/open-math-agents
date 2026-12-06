import OMAStatements.S_mse_1690426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1690426.main := by
  intro hs
  have hb : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 / Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    intro n
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    calc Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ Real.sqrt (((n : ℝ) + 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) + 2 := Real.sqrt_sq (by positivity)
  have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 2)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hb hs
  have h3 := (summable_nat_add_iff 2).not.mpr Real.not_summable_one_div_natCast
  exact h3 (by simpa using h2)
