import OMAStatements.S_mse_1515284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1515284.main := by
  intro a ha hr n hn
  obtain ⟨q, hq⟩ := hr
  obtain ⟨k, rfl⟩ := hn
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h0 : a = 0 := by simpa using hq
    exact ha.ne_zero h0
  have e : a ^ (2 * k + 1) = a * ((q ^ k : ℚ) : ℝ) := by
    rw [pow_succ, pow_mul, hq]
    push_cast
    ring
  rw [e]
  exact ha.mul_ratCast (pow_ne_zero k hq0)
