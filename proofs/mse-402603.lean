import OMAStatements.S_mse_402603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_402603.main := by
  intro n hn ⟨h1, h2⟩
  have h8 : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hm : ∀ k : ℕ, 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  rcases hm n with h | h
  · have hd : 3 ∣ 2 ^ n - 1 := by omega
    rcases h1.eq_one_or_self_of_dvd 3 hd with h3 | h3 <;> omega
  · have hd : 3 ∣ 2 ^ n + 1 := by omega
    rcases h2.eq_one_or_self_of_dvd 3 hd with h3 | h3 <;> omega
