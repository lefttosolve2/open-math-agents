import OMAStatements.S_arxiv_2503_11847
import Mathlib

/-!
With r = rearRadius t and r' = 1 / (2π) / (2r) its derivative, the derivatives of the rear track are
r' cos t - r sin t and r' sin t + r cos t, whose squares add up to r'^2 + r^2 = s^2. The squared front
radius is then r^2 + 2 r r' / s + 1, and since 2 r r' = 1 / (2π) and r^2 = t / (2π), the term
2 r r' / s equals the square root of (2t/π) / (1 + 4t^2) (compare squares under the root).
-/

open OMA.S_arxiv_2503_11847 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hpi := Real.pi_pos
  have ht0 : 0 < t := by linarith
  have hq : 0 < t / (2 * Real.pi) := div_pos ht0 (by positivity)
  have hR : HasDerivAt rearRadius (1 / (2 * Real.pi) / (2 * rearRadius t)) t := by
    have := ((hasDerivAt_id' (x := t)).div_const (2 * Real.pi)).sqrt hq.ne'
    exact this
  have hX : HasDerivAt rearX (1 / (2 * Real.pi) / (2 * rearRadius t) * Real.cos t +
      rearRadius t * -Real.sin t) t := hR.mul (Real.hasDerivAt_cos t)
  have hY : HasDerivAt rearY (1 / (2 * Real.pi) / (2 * rearRadius t) * Real.sin t +
      rearRadius t * Real.cos t) t := hR.mul (Real.hasDerivAt_sin t)
  have hr2 : rearRadius t ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt hq.le
  have hr : 0 < rearRadius t := Real.sqrt_pos.2 hq
  have hfr : frontRadius t = Real.sqrt ((rearRadius t * Real.cos t + deriv rearX t /
      Real.sqrt (deriv rearX t ^ 2 + deriv rearY t ^ 2)) ^ 2 +
      (rearRadius t * Real.sin t + deriv rearY t /
      Real.sqrt (deriv rearX t ^ 2 + deriv rearY t ^ 2)) ^ 2) := rfl
  rw [hfr, hX.deriv, hY.deriv]
  congr 1
  generalize rearRadius t = r at hr hr2 ⊢
  have hrr' : 2 * r * (1 / (2 * Real.pi) / (2 * r)) = 1 / (2 * Real.pi) := by
    linear_combination (1 / (2 * Real.pi)) * mul_inv_cancel₀ hr.ne'
  generalize 1 / (2 * Real.pi) / (2 * r) = r' at hrr' ⊢
  have hS : (r' * Real.cos t + r * -Real.sin t) ^ 2 + (r' * Real.sin t + r * Real.cos t) ^ 2 =
      r' ^ 2 + r ^ 2 := by
    linear_combination (r' ^ 2 + r ^ 2) * Real.sin_sq_add_cos_sq t
  rw [hS]
  have hpos : 0 < r' ^ 2 + r ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hr 2)
  have hσ : 0 < Real.sqrt (r' ^ 2 + r ^ 2) := Real.sqrt_pos.2 hpos
  have hσ2 : Real.sqrt (r' ^ 2 + r ^ 2) ^ 2 = r' ^ 2 + r ^ 2 := Real.sq_sqrt hpos.le
  have hu : 0 ≤ 2 * r * r' := by
    rw [hrr']
    positivity
  have h2t : 0 ≤ 2 * t / Real.pi := div_nonneg (by linarith) hpi.le
  have hQ : Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) =
      2 * r * r' / Real.sqrt (r' ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_div h2t, ← Real.sqrt_sq hu, ← Real.sqrt_div (sq_nonneg (2 * r * r'))]
    congr 1
    rw [div_eq_div_iff (by positivity) hpos.ne']
    linear_combination (2 * t / Real.pi - 4 * r' ^ 2) * hr2 +
      (-4 * t ^ 2 * (2 * r * r' + 1 / (2 * Real.pi))) * hrr'
  rw [hQ, ← hr2]
  generalize Real.sqrt (r' ^ 2 + r ^ 2) = σ at hσ hσ2 ⊢
  linear_combination (r ^ 2 + 2 * r * r' * σ⁻¹ + (r' ^ 2 + r ^ 2) * σ⁻¹ ^ 2) *
      Real.sin_sq_add_cos_sq t + (-(σ⁻¹ ^ 2)) * hσ2 + (σ * σ⁻¹ + 1) * mul_inv_cancel₀ hσ.ne'
