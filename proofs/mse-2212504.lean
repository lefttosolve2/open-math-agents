import OMAStatements.S_mse_2212504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2212504.main := by
  intro hs
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.mul_left 2)
    push_cast
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by exact_mod_cast h2))
