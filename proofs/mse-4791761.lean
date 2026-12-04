import OMAStatements.S_mse_4791761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4791761.main := by
  have key : ∀ n : ℕ, (49 : ℤ) ∣ ((7 * (n : ℤ) + 1) * 6 ^ n + (-1) ^ (n + 1)) ∧ (7 : ℤ) ∣ 6 ^ n - (-1) ^ n := by
    intro n
    induction n with
    | zero => constructor <;> norm_num
    | succ k ih =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
      constructor
      · refine ⟨6 * a + (-1) ^ k + 6 * b, ?_⟩
        push_cast
        linear_combination 6 * ha + 42 * hb
      · refine ⟨6 * b + (-1) ^ k, ?_⟩
        linear_combination 6 * hb
  intro n
  exact (key n).1
