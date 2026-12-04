import OMAStatements.S_mse_1216720
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1216720.main := by
  intro a b
  constructor
  · intro h
    by_cases ha : a < 3
    · have hb : b ≤ 3 := by
        have : 2 ^ a ≤ 4 := by
          calc 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 4 := by norm_num
        nlinarith
      interval_cases a <;> interval_cases b <;> omega
    · push_neg at ha
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
      have h8 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
      have hb8 : b ^ 2 % 8 = 5 := by omega
      have hm : b ^ 2 % 8 = (b % 8) ^ 2 % 8 := Nat.pow_mod b 2 8
      have hc : b % 8 < 8 := Nat.mod_lt _ (by norm_num)
      generalize b % 8 = r at hm hc
      interval_cases r <;> omega
  · rintro ⟨rfl, rfl⟩
    norm_num
