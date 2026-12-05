import OMAStatements.S_mse_1584594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1584594.main := by
  intro n
  constructor
  · intro hp
    have hd : n ^ 2 + n + 1 ∣ n ^ 8 + n + 1 := by
      have h : ((n : ℤ) ^ 2 + n + 1) ∣ (n : ℤ) ^ 8 + n + 1 :=
        ⟨(n : ℤ) ^ 6 - n ^ 5 + n ^ 3 - n ^ 2 + 1, by ring⟩
      exact_mod_cast h
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · have h0 : n = 0 := by nlinarith
      subst h0
      norm_num at hp
    · by_contra hn
      have h2 : 2 ≤ n := by
        rcases Nat.lt_or_ge n 2 with h' | h'
        · interval_cases n
          · norm_num at hp
          · exact absurd rfl hn
        · exact h'
      have : n ^ 2 < n ^ 8 := Nat.pow_lt_pow_right h2 (by norm_num)
      omega
  · rintro rfl
    norm_num
