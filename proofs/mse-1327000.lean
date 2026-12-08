import OMAStatements.S_mse_1327000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1327000.main := by
  constructor
  · exact ⟨5, 42857, by norm_num, by norm_num, by norm_num⟩
  · rintro N ⟨k, m, hm, rfl, h⟩
    rcases Nat.lt_or_ge k 5 with hk | hk
    · interval_cases k <;> simp at hm h ⊢ <;> omega
    · have h7 : 7 * (10 ^ k + m) + 1 = 10 * 10 ^ k := by omega
      have hp : 10 ^ 5 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at hp
      omega
