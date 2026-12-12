import OMAStatements.S_mse_1752731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1752731.main := by
  intro x y z hx hy hz h
  have amgm : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → 27 * (u * v * w) ≤ (u + v + w) ^ 3 := by
    intro u v w hu hv hw
    nlinarith [mul_nonneg (add_pos (add_pos hu hv) hw).le (add_nonneg (add_nonneg (sq_nonneg (u - v)) (sq_nonneg (v - w))) (sq_nonneg (w - u))), mul_nonneg hu.le (sq_nonneg (v - w)), mul_nonneg hv.le (sq_nonneg (w - u)), mul_nonneg hw.le (sq_nonneg (u - v))]
  have cube : ∀ t : ℝ, 0 < t → 27 ≤ t ^ 3 → 3 ≤ t := by
    intro t ht h27
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (by positivity : (0:ℝ) < t ^ 2 + 3 * t + 9)]
  have hp : 3 ≤ x + y + z := cube _ (by linarith) (by linarith [amgm x y z hx hy hz])
  have hq : 3 ≤ x * y + y * z + z * x := by
    have h2 := amgm (x * y) (y * z) (z * x) (mul_pos hx hy) (mul_pos hy hz) (mul_pos hz hx)
    have e : x * y * (y * z) * (z * x) = (x * y * z) ^ 2 := by ring
    have hr2 : 1 ≤ (x * y * z) ^ 2 := by nlinarith
    rw [e] at h2
    exact cube _ (by positivity) (by linarith)
  have base : 0 ≤ (x + y + z - 1) * (x + y + z - 3) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by nlinarith [base], ⟨fun heq => ?_, ?_⟩⟩
  · have hp3' : x + y + z ≤ 3 := by nlinarith [base]
    have hz' : z = 3 - x - y := by linarith
    subst hz'
    have hxy : (x - y) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - (3 - x - y)), sq_nonneg ((3 - x - y) - x), mul_nonneg hx.le (sq_nonneg (y - (3 - x - y))), mul_nonneg hy.le (sq_nonneg ((3 - x - y) - x)), mul_nonneg hz.le (sq_nonneg (x - y))]
    have hyz : (y - (3 - x - y)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - (3 - x - y)), sq_nonneg ((3 - x - y) - x), mul_nonneg hx.le (sq_nonneg (y - (3 - x - y))), mul_nonneg hy.le (sq_nonneg ((3 - x - y) - x)), mul_nonneg hz.le (sq_nonneg (x - y))]
    have e1 := (pow_eq_zero_iff two_ne_zero).1 hxy
    have e2 := (pow_eq_zero_iff two_ne_zero).1 hyz
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
