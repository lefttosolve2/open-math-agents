import OMAStatements.S_mse_3139279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3139279.main := by
  have key : ∀ n : ℕ, (n % 2 = 0 ∧ 7 ^ n % 8 = 1) ∨ (n % 2 = 1 ∧ 7 ^ n % 8 = 7) := by
    intro n
    induction n with
    | zero => left; norm_num
    | succ n ih =>
      rw [pow_succ]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; omega
      · left; omega
  intro n
  rcases key n with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro h <;> omega
