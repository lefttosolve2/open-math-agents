import OMAStatements.S_mse_1127043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1127043.main := by
  intro x
  have hit : ∀ n : ℕ, ∀ y : ℝ, (fun y : ℝ => y ^ 2 + 12 * y + 30)^[n] y = (y + 6) ^ (2 ^ n) - 6 := by
    intro n
    induction n with
    | zero =>
      intro y
      simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', ih]
      try dsimp only
      rw [show 2 ^ (k + 1) = 2 ^ k * 2 from pow_succ 2 k, pow_mul]
      ring
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (6 : ℝ) ^ ((1 : ℝ) / 32) := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    positivity
  have hr32 : r ^ 32 = 6 := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hit 5, ← hrdef, show (2 : ℕ) ^ 5 = 32 by norm_num]
  constructor
  · intro h
    have h' : (x + 6) ^ 32 = r ^ 32 := by
      rw [hr32]
      linarith
    have e1 : |x + 6| ^ 32 = r ^ 32 := by
      rw [Even.pow_abs ⟨16, rfl⟩]
      exact h'
    have habs : |x + 6| = r := by
      first
        | exact (pow_left_inj₀ (abs_nonneg _) hr.le (by norm_num)).mp e1
        | exact (pow_left_inj (abs_nonneg _) hr.le (by norm_num)).mp e1
    rcases (abs_eq hr.le).mp habs with h1 | h1
    · left
      linarith
    · right
      linarith
  · rintro (h | h)
    · rw [h, show -6 + r + 6 = r by ring, hr32]
      norm_num
    · rw [h, show -6 - r + 6 = -r by ring, Even.neg_pow ⟨16, rfl⟩, hr32]
      norm_num
