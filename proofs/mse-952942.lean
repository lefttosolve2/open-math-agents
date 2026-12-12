import OMAStatements.S_mse_952942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_952942.main := by
  intro n
  constructor
  · intro hp
    rcases n with _ | k
    · rfl
    · have h : 2 ^ (2 ^ (k + 1)) % 3 = 1 := by
        rw [pow_succ, mul_comm, pow_mul, Nat.pow_mod]
        norm_num
      have h3 : 3 ∣ 2 ^ (2 ^ (k + 1)) + 5 := by omega
      rcases hp.eq_one_or_self_of_dvd 3 h3 with h | h
      · norm_num at h
      · have h5 : 5 ≤ 2 ^ (2 ^ (k + 1)) + 5 := Nat.le_add_left _ _
        rw [← h] at h5
        norm_num at h5
  · rintro rfl
    norm_num
