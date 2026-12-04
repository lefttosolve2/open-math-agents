import OMAStatements.S_arxiv_2503_11847

open OMA.S_arxiv_2503_11847

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  let r := rearRadius t
  let v := r / (2 * t)
  let c := Real.cos t
  let s := Real.sin t
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity : 0 < 2 * Real.pi) ht
  have harg : 0 < t / (2 * Real.pi) := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr harg
  have hrsq : r ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt harg.le
  have hv : 0 < v := by dsimp [v]; positivity
  have hderiv : HasDerivAt rearRadius v t := by
    have hd := (Real.hasDerivAt_sqrt harg.ne').comp t ((hasDerivAt_id t).div_const (2 * Real.pi))
    have he : 1 / (2 * r) * (1 / (2 * Real.pi)) = v := by
      have hmul := (eq_div_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mp hrsq
      dsimp [v]
      field_simp [Real.pi_ne_zero, hr.ne', ht₀.ne']
      nlinarith only [hmul]
    rw [← he]
    exact hd
  have hdx : deriv rearX t = v * c - r * s := by
    change deriv (rearRadius * Real.cos) t = _
    simpa only [mul_neg, sub_eq_add_neg] using (hderiv.mul (Real.hasDerivAt_cos t)).deriv
  have hdy : deriv rearY t = v * s + r * c := by
    change deriv (rearRadius * Real.sin) t = _
    exact (hderiv.mul (Real.hasDerivAt_sin t)).deriv
  let dx := v * c - r * s
  let dy := v * s + r * c
  let speed := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hcross : c * dx + s * dy = v := by
    dsimp [dx, dy]
    linear_combination v * hc
  have hnorm : dx ^ 2 + dy ^ 2 = v ^ 2 + r ^ 2 := by
    dsimp [dx, dy]
    linear_combination (v ^ 2 + r ^ 2) * hc
  have hspeed : speed = v * Real.sqrt (1 + 4 * t ^ 2) := by
    unfold speed
    rw [hnorm, show v ^ 2 + r ^ 2 = v ^ 2 * (1 + 4 * t ^ 2) by
      dsimp [v]; field_simp [ht₀.ne']; ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv.le]
  have hspeed₀ : 0 < speed := by rw [hspeed]; positivity
  have hspeed_sq : speed ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  have hscale : 2 * r = Real.sqrt (2 * t / Real.pi) := by
    rw [show 2 * t / Real.pi = 4 * (t / (2 * Real.pi)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    rfl
  unfold frontRadius
  rw [hdx, hdy]
  change Real.sqrt ((r * c + dx / speed) ^ 2 + (r * s + dy / speed) ^ 2) = _
  congr 1
  calc
    _ = r ^ 2 * (c ^ 2 + s ^ 2) +
          2 * r * (c * dx + s * dy) / speed + (dx ^ 2 + dy ^ 2) / speed ^ 2 := by ring
    _ = 1 + t / (2 * Real.pi) + Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) := by
      rw [hc, hcross, ← hspeed_sq, div_self (pow_ne_zero _ hspeed₀.ne'), hrsq, hspeed, ← hscale]
      field_simp [hv.ne', show Real.sqrt (1 + 4 * t ^ 2) ≠ 0 by positivity]
      ring
