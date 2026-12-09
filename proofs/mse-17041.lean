import OMAStatements.S_mse_17041
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_17041.main := by
  have key : ∀ n : ℕ, 7 ∣ 4 * 9 ^ n + 3 * 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨2 * c + 4 * 9 ^ k, by rw [pow_succ, pow_succ]; linarith⟩
  exact fun n _ => key n
