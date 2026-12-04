import OMAStatements.S_mse_1486648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1486648.main := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have key : ∀ m : ℕ, ∃ u : ℤ, (5 : ℤ) ^ (2 ^ m) = 1 + 2 ^ (m + 2) * (2 * u + 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u + 2 ^ m * (2 * u + 1) ^ 2, ?_⟩
      rw [pow_succ, pow_mul, hu]
      ring
  have h22 : n + 3 - 2 = n + 1 := by omega
  rw [h22]
  apply orderOf_eq_prime_pow
  · intro h
    obtain ⟨u, hu⟩ := key n
    have h1 : (((5 : ℤ) ^ (2 ^ n) - 1 : ℤ) : ZMod (2 ^ (n + 3))) = 0 := by
      push_cast
      rw [h, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hu] at h1
    have e : (1 + 2 ^ (n + 2) * (2 * u + 1) - 1 : ℤ) = 2 ^ (n + 2) * (2 * u + 1) := by ring
    rw [e] at h1
    push_cast at h1
    have e2 : (2 : ℤ) ^ (n + 3) = 2 ^ (n + 2) * 2 := by ring
    rw [e2] at h1
    have h2 := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (n + 2) ≠ 0)).mp h1
    omega
  · obtain ⟨u, hu⟩ := key (n + 1)
    have h1 : (((5 : ℤ) ^ (2 ^ (n + 1)) - 1 : ℤ) : ZMod (2 ^ (n + 3))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hu]
      push_cast
      exact ⟨2 * u + 1, by ring⟩
    push_cast at h1
    exact sub_eq_zero.mp h1
