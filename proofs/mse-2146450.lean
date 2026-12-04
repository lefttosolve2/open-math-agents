import OMAStatements.S_mse_2146450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2146450.main := by
  intro p hp h3
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨m, hm⟩ : ∃ m, p + 1 = 2 * m := ⟨(p + 1) / 2, by omega⟩
  rw [hm]
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * m ∣ Nat.factorial m := by
    rw [hk, Nat.factorial_succ, mul_comm 2]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by norm_num) (by omega))
  exact h1.trans (Nat.factorial_dvd_factorial (by omega))
