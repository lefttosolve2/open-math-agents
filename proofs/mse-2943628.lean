import OMAStatements.S_mse_2943628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2943628.main := by
  intro a b c ha hb hc h
  have key : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u * v + v * w + w * u = 1 → u / Real.sqrt (u ^ 2 + 1) ≤ (u / (u + v) + u / (u + w)) / 2 := by
    intro u v w hu hv hw huvw
    have he : u ^ 2 + 1 = (u + v) * (u + w) := by linear_combination (-1 : ℝ) * huvw
    rw [he]
    have hx : 0 < u + v := by linarith
    have hy : 0 < u + w := by linarith
    have hxy : 0 < (u + v) * (u + w) := mul_pos hx hy
    have hs := Real.sq_sqrt hxy.le
    have hs0 : 0 < Real.sqrt ((u + v) * (u + w)) := Real.sqrt_pos.2 hxy
    have hsum : 0 < 2 * Real.sqrt ((u + v) * (u + w)) + ((u + v) + (u + w)) := by linarith
    have h2 : 2 * Real.sqrt ((u + v) * (u + w)) ≤ (u + v) + (u + w) := by
      nlinarith [sq_nonneg ((u + v) - (u + w))]
    have h3 : 2 * ((u + v) * (u + w)) ≤ Real.sqrt ((u + v) * (u + w)) * ((u + v) + (u + w)) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hs0.le]
    rw [div_add_div _ _ hx.ne' hy.ne', div_div, div_le_div_iff₀ hs0 (mul_pos hxy two_pos)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hu.le]
  have k1 := key a b c ha hb hc h
  have k2 := key b c a hb hc ha (by linarith)
  have k3 := key c a b hc ha hb (by linarith)
  have s1 : a / (a + b) + b / (b + a) = 1 := by
    rw [add_comm b a, ← add_div, div_self (by linarith : (0:ℝ) < a + b).ne']
  have s2 : b / (b + c) + c / (c + b) = 1 := by
    rw [add_comm c b, ← add_div, div_self (by linarith : (0:ℝ) < b + c).ne']
  have s3 : c / (c + a) + a / (a + c) = 1 := by
    rw [add_comm a c, ← add_div, div_self (by linarith : (0:ℝ) < c + a).ne']
  linarith
