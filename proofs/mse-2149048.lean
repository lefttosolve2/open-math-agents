import OMAStatements.S_mse_2149048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2149048.main := by
  intro p n hp h
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ n = 3 * t + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have e : (3 * t + r) ^ 3 = 27 * t ^ 3 + 27 * t ^ 2 * r + 9 * t * r ^ 2 + r ^ 3 := by ring
  rw [e] at h
  interval_cases r
  · norm_num at h
    omega
  · norm_num at h
    have h3 : 3 ∣ p := ⟨3 * t ^ 3 + 3 * t ^ 2 + t, by omega⟩
    have := hp.eq_one_or_self_of_dvd 3 h3
    have := Nat.le_self_pow (by norm_num : 3 ≠ 0) t
    omega
  · norm_num at h
    omega
