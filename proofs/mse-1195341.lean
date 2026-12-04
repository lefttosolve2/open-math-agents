import OMAStatements.S_mse_1195341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1195341.main := by
  rintro n hn ⟨m, rfl⟩ h
  have hx : 2 ^ 4 ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show 4 * (3 * m) = 4 * m * 3 by ring, pow_mul] at h
  have hd : 2 ^ (4 * m) + 1 ∣ (2 ^ (4 * m)) ^ 3 + 1 := by
    have := (show Odd 3 by decide).nat_add_dvd_pow_add_pow (2 ^ (4 * m)) 1
    rwa [one_pow] at this
  generalize 2 ^ (4 * m) = x at hx h hd
  have e : x ^ 3 = x * (x * x) := by ring
  have h3 : x < x ^ 3 := by rw [e]; nlinarith
  rcases h.eq_one_or_self_of_dvd _ hd with e1 | e1 <;> omega
