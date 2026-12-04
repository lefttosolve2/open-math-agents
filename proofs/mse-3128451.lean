import OMAStatements.S_mse_3128451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3128451.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self ((k : ℤ) - 1)
    have e : (5 : ℤ) ^ (k + 1) - 8 * ((k + 1 : ℕ) : ℤ) ^ 2 + 4 * ((k + 1 : ℕ) : ℤ) - 1 = 5 * ((5 : ℤ) ^ k - 8 * (k : ℤ) ^ 2 + 4 * (k : ℤ) - 1) + 32 * (((k : ℤ) - 1) * ((k : ℤ) - 1 + 1)) := by
      push_cast
      ring
    rw [e, hr]
    exact dvd_add (dvd_mul_of_dvd_right ih 5) ⟨r, by ring⟩
