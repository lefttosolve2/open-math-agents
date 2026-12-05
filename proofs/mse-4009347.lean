import OMAStatements.S_mse_4009347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4009347.main := by
  intro a h0 hrec
  have hpos : ∀ n, 0 < a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih => rw [hrec]; positivity
  have hsq : ∀ n : ℕ, a 0 ^ 2 + 2 * (n : ℝ) ≤ a n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [hrec]
      have hk := hpos k
      have e : a k * (1 / a k) = 1 := mul_one_div_cancel hk.ne'
      push_cast
      nlinarith [sq_nonneg (1 / a k)]
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M ^ 2)
  have h1 := hsq n
  have h2 := hM n
  have h3 := hpos n
  nlinarith [sq_nonneg (a 0), mul_le_mul h2 h2 h3.le (h3.le.trans h2), Nat.cast_nonneg (α := ℝ) n]
