import OMAStatements.S_mse_2128452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2128452.main := by
  intro hs
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left 5)
    push_cast
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have e : 5 * (1 / (4 * (n : ℝ) + 1)) = 1 / ((4 * (n : ℝ) + 1) / 5) := by
      have h4 : (4 * (n : ℝ) + 1) ≠ 0 := by positivity
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [e]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp h1)
