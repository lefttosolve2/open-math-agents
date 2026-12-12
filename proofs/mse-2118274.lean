import OMAStatements.S_mse_2118274
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2118274.main := by
  intro n hn
  have h6 : 5 ^ (6 * n) % 7 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have key : ∀ m : ℕ, (m % 6 = 0 ∧ 5 ^ m % 7 = 1) ∨ (m % 6 = 1 ∧ 5 ^ m % 7 = 5) ∨ (m % 6 = 2 ∧ 5 ^ m % 7 = 4) ∨
      (m % 6 = 3 ∧ 5 ^ m % 7 = 6) ∨ (m % 6 = 4 ∧ 5 ^ m % 7 = 2) ∨ (m % 6 = 5 ∧ 5 ^ m % 7 = 3) := by
    intro m
    induction m with
    | zero => left; norm_num
    | succ m ih =>
      rw [pow_succ]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; omega
      · right; right; left; omega
      · right; right; right; left; omega
      · right; right; right; right; left; omega
      · right; right; right; right; right; omega
      · left; omega
  rcases key n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
