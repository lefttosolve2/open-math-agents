import OMAStatements.S_mse_1171572
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1171572.main := by
  intro x h1 h2 hrec
  have key : ∀ n : ℕ, x (n + 1) = 1 / (Nat.factorial n : ℝ) ∧ x (n + 2) = 1 / (Nat.factorial (n + 1) : ℝ) := by
    intro n
    induction n with
    | zero => simp [h1, h2]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr := hrec (k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega, ih.1, ih.2] at hr
      rw [show k + 1 + 2 = k + 2 + 1 by ring, hr, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
      push_cast
      rw [div_div, div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
      ring
  have hfun : (fun i : ℕ => x (i + 1)) = fun i : ℕ => (1 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    funext i
    rw [(key i).1, one_pow]
  rw [hfun, Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
