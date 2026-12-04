import OMAStatements.S_mse_3960474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3960474.main := by
  intro a b c ha hb hc h1
  have amgm : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    intro x y z hx hy hz
    nlinarith [mul_nonneg (add_pos (add_pos hx hy) hz).le (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x))), mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)), mul_nonneg hz.le (sq_nonneg (x - y))]
  have cube : ∀ t : ℝ, 0 < t → 27 ≤ t ^ 3 → 3 ≤ t := by
    intro t ht h
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (by positivity : (0:ℝ) < t ^ 2 + 3 * t + 9)]
  have hp : 3 ≤ a + b + c := by
    have := amgm a b c ha hb hc
    rw [h1] at this
    exact cube _ (by linarith) (by linarith)
  have hq : 3 ≤ a * b + b * c + c * a := by
    have := amgm (a * b) (b * c) (c * a) (mul_pos ha hb) (mul_pos hb hc) (mul_pos hc ha)
    have e : a * b * (b * c) * (c * a) = 1 := by
      rw [show a * b * (b * c) * (c * a) = (a * b * c) ^ 2 by ring, h1]; norm_num
    rw [e] at this
    exact cube _ (by positivity) (by linarith)
  have ea : a * b * c * a = a := by rw [h1, one_mul]
  have eb : a * b * c * b = b := by rw [h1, one_mul]
  have ec : a * b * c * c = c := by rw [h1, one_mul]
  have pa : (0:ℝ) < 1 + a := by linarith
  have pb : (0:ℝ) < 1 + b := by linarith
  have pc : (0:ℝ) < 1 + c := by linarith
  rw [div_add_div _ _ pa.ne' pb.ne', div_add_div _ _ (mul_pos pa pb).ne' pc.ne', div_le_div_iff₀ (mul_pos (mul_pos pa pb) pc) (by norm_num)]
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0:ℝ) ≤ a + b + c), mul_nonneg (sub_nonneg.2 hq) (by linarith : (0:ℝ) ≤ a + b + c - 1)]
