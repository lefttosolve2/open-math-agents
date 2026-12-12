import OMAStatements.S_mse_1854606
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1854606.main := by
  have h : ∀ n : ℕ, 3 ∣ 4 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hp : 0 < 4 ^ k := by positivity
      rw [pow_succ]
      omega
  exact fun n _ => h n
