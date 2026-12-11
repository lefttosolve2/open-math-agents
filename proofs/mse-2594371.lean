import OMAStatements.S_mse_2594371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2594371.main := by
  have key : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, m % 2 = 1 ∧ 3 ^ (2 ^ n) = 1 + 2 ^ (n + 2) * m := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, by norm_num, by norm_num⟩
    | succ n hn ih =>
      obtain ⟨m, hm, he⟩ := ih
      refine ⟨m + 2 ^ (n + 1) * m ^ 2, ?_, ?_⟩
      · rw [show m + 2 ^ (n + 1) * m ^ 2 = m + 2 * (2 ^ n * m ^ 2) by ring, Nat.add_mul_mod_self_left]
        exact hm
      · rw [show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul, he]
        ring
  intro n hn
  obtain ⟨m, hm, he⟩ := key n hn
  rw [he, Nat.add_sub_cancel_left]
  constructor
  · exact Dvd.intro m rfl
  · intro h
    rw [show 2 ^ (n + 3) = 2 ^ (n + 2) * 2 by ring] at h
    have h2 := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h
    omega
