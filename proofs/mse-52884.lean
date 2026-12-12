import OMAStatements.S_mse_52884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_52884.main := by
  intro a m n hnm
  have h1 : a ^ (2 ^ n) + 1 ∣ a ^ (2 ^ (n + 1)) - 1 :=
    ⟨a ^ (2 ^ n) - 1, by rw [pow_succ, pow_mul]; ring⟩
  obtain ⟨k, hk⟩ : ∃ k, m = n + 1 + k := ⟨m - (n + 1), by omega⟩
  have h2 : a ^ (2 ^ (n + 1)) - 1 ∣ a ^ (2 ^ m) - 1 := by
    rw [hk, show 2 ^ (n + 1 + k) = 2 ^ (n + 1) * 2 ^ k from pow_add 2 (n + 1) k, pow_mul]
    simpa using sub_dvd_pow_sub_pow (a ^ 2 ^ (n + 1)) 1 (2 ^ k)
  exact h1.trans h2
