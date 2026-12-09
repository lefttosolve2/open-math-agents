import OMAStatements.S_mse_1565064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1565064.main := by
  intro n
  have key : ∀ n : ℕ, ∃ u : ℕ, 10 ^ 3 ^ n = 1 + 3 ^ (n + 2) * u ∧ ¬ 3 ∣ u := by
    intro n
    induction n with
    | zero => exact ⟨1, by norm_num, by norm_num⟩
    | succ m ih =>
      obtain ⟨u, hu, hu3⟩ := ih
      refine ⟨u + 3 * (3 ^ (m + 1) * u ^ 2 + 3 ^ (2 * m + 2) * u ^ 3), ?_, ?_⟩
      · rw [pow_succ, pow_mul, hu]
        ring
      · intro h
        exact hu3 ((Nat.dvd_add_left (dvd_mul_right 3 _)).mp h)
  obtain ⟨u, hu, hu3⟩ := key n
  have e : 10 ^ 3 ^ n - 1 = 3 ^ (n + 2) * u := by omega
  rw [e]
  refine ⟨dvd_mul_right _ _, ?_⟩
  intro h
  rw [show 3 ^ (n + 3) = 3 ^ (n + 2) * 3 by ring] at h
  exact hu3 ((Nat.mul_dvd_mul_iff_left (by positivity)).mp h)
