import OMAStatements.S_mse_2454402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2454402.main := by
  intro n
  have key : ∀ m : ℕ, (m % 6 = 0 ∧ 2 ^ m % 7 = 1 ∧ 3 ^ m % 7 = 1) ∨ (m % 6 = 1 ∧ 2 ^ m % 7 = 2 ∧ 3 ^ m % 7 = 3) ∨
      (m % 6 = 2 ∧ 2 ^ m % 7 = 4 ∧ 3 ^ m % 7 = 2) ∨ (m % 6 = 3 ∧ 2 ^ m % 7 = 1 ∧ 3 ^ m % 7 = 6) ∨
      (m % 6 = 4 ∧ 2 ^ m % 7 = 2 ∧ 3 ^ m % 7 = 4) ∨ (m % 6 = 5 ∧ 2 ^ m % 7 = 4 ∧ 3 ^ m % 7 = 5) := by
    intro m
    induction m with
    | zero => left; norm_num
    | succ m ih =>
      rw [pow_succ, pow_succ]
      rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · right; left; omega
      · right; right; left; omega
      · right; right; right; left; omega
      · right; right; right; right; left; omega
      · right; right; right; right; right; omega
      · left; omega
  rcases key n with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
