import OMAStatements.S_mse_2237441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2237441.main := by
  have h : ∀ n : ℕ, 3 * n + 1 ≤ 4 ^ n ∧ 9 ∣ 4 ^ n - 3 * n - 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [pow_succ]
      constructor <;> omega
  exact fun n => (h n).2
