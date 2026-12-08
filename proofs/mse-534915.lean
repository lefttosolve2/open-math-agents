import OMAStatements.S_mse_534915
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_534915.main := by
  set a : ℕ → ℝ := fun n => (2 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 / ((2 * n + 1).factorial : ℝ) with ha
  have hpos : ∀ n, 0 ≤ a n := fun n => by
    simp only [ha]
    positivity
  have hrec : ∀ n : ℕ, a (n + 1) = a n * (((n : ℝ) + 1) / (2 * n + 3)) := by
    intro n
    simp only [ha]
    have hf : ((2 * (n + 1) + 1).factorial : ℝ) = (2 * n + 3) * (2 * n + 2) * ((2 * n + 1).factorial : ℝ) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hg : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf, hg]
    have h1 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    first
    | (field_simp; ring)
    | (field_simp; done)
  have hb : ∀ n : ℕ, a n ≤ (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp [ha]
    | succ k ih =>
      rw [hrec, pow_succ]
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hq : ((k : ℝ) + 1) / (2 * k + 3) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul ih hq (by positivity) (by positivity)
  exact squeeze_zero hpos hb (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
