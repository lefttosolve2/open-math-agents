import OMAStatements.S_mse_3446925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3446925.main := by
  intro a b c ha hb hc
  have amgm : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    intro x y z hx hy hz
    nlinarith [mul_nonneg (add_pos (add_pos hx hy) hz).le (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x))), mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)), mul_nonneg hz.le (sq_nonneg (x - y))]
  have cube : ∀ t : ℝ, 0 < t → 27 ≤ t ^ 3 → 3 ≤ t := by
    intro t ht h
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (by positivity : (0:ℝ) < t ^ 2 + 3 * t + 9)]
  have key : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x * y * z = 1 → x + y + z ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
    intro x y z hx hy hz h
    have hs : 3 ≤ x + y + z := by
      have := amgm x y z hx hy hz
      rw [h] at this
      exact cube _ (by linarith) (by linarith)
    nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 1), sq_nonneg (z - 1)]
  have hxyz : a / b * (b / c) * (c / a) = 1 := by
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
    ring
  rw [← div_pow, ← div_pow, ← div_pow]
  exact key _ _ _ (div_pos ha hb) (div_pos hb hc) (div_pos hc ha) hxyz
