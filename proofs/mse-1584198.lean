import OMAStatements.S_mse_1584198
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1584198.main := by
  intro f hf
  have step : ∀ x h : ℝ, ∀ n : ℕ, f (x + n * h) - f x ≤ n * (6 * h ^ 2) := by
    intro x h n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hf (x + n * h) h
      have e : x + ((n + 1 : ℕ) : ℝ) * h = x + n * h + h := by push_cast; ring
      rw [e]
      push_cast
      linarith
  have key : ∀ x y : ℝ, f y - f x ≤ 0 := by
    intro x y
    by_contra hpos
    push_neg at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (6 * (y - x) ^ 2 / (f y - f x))
    have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : (y - x) / ((n : ℝ) + 1) * ((n : ℝ) + 1) = y - x := div_mul_cancel₀ _ hm.ne'
    have h1 := step x ((y - x) / ((n : ℝ) + 1)) (n + 1)
    push_cast at h1
    have e : x + ((n : ℝ) + 1) * ((y - x) / ((n : ℝ) + 1)) = y := by
      rw [mul_comm, hq]
      ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hm.le
    have e2 : ((n : ℝ) + 1) * (6 * ((y - x) / ((n : ℝ) + 1)) ^ 2) * ((n : ℝ) + 1)
        = 6 * (y - x) ^ 2 := by
      have e3 : ((n : ℝ) + 1) * (6 * ((y - x) / ((n : ℝ) + 1)) ^ 2) * ((n : ℝ) + 1)
          = 6 * ((y - x) / ((n : ℝ) + 1) * ((n : ℝ) + 1)) ^ 2 := by ring
      rw [e3, hq]
    rw [e2] at h2
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  intro x y
  linarith [key x y, key y x]
