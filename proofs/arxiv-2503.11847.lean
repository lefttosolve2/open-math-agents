import OMAStatements.S_arxiv_2503_11847

namespace OMA.P_arxiv_2503_11847

open OMA.S_arxiv_2503_11847

theorem solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hrad_arg : 0 < t / (2 * Real.pi) := by positivity
  let r : ℝ := rearRadius t
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad_arg
  have hr_sq : r ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt hrad_arg.le
  have hr_deriv : HasDerivAt rearRadius (r / (2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
    have h2 : HasDerivAt rearRadius ((1 / (2 * Real.pi)) / (2 * r)) t :=
      h1.sqrt hrad_arg.ne'
    refine h2.congr_deriv ?_
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hpi_ne : Real.pi ≠ 0 := hpi.ne'
    have hmul : r * (2 * Real.pi * r) = t := by
      calc r * (2 * Real.pi * r) = 2 * Real.pi * r ^ 2 := by ring
        _ = 2 * Real.pi * (t / (2 * Real.pi)) := by rw [hr_sq]
        _ = t := by field_simp [hpi_ne]
    field_simp [hpi_ne, hr_ne, ht_ne]
    nlinarith [hmul]
  have hdx : deriv rearX t = (r / (2 * t)) * Real.cos t - r * Real.sin t := by
    have h : HasDerivAt rearX ((r / (2 * t)) * Real.cos t + r * (-Real.sin t)) t :=
      hr_deriv.mul (Real.hasDerivAt_cos t)
    rw [h.deriv]; ring
  have hdy : deriv rearY t = (r / (2 * t)) * Real.sin t + r * Real.cos t := by
    have h : HasDerivAt rearY ((r / (2 * t)) * Real.sin t + r * Real.cos t) t :=
      hr_deriv.mul (Real.hasDerivAt_sin t)
    exact h.deriv
  unfold frontRadius
  dsimp only
  rw [hdx, hdy]
  set dx := r / (2 * t) * Real.cos t - r * Real.sin t
  set dy := r / (2 * t) * Real.sin t + r * Real.cos t
  have hspeed_sq : dx ^ 2 + dy ^ 2 = (r / (2 * t)) ^ 2 * (1 + 4 * t ^ 2) := by
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have h1 : dx ^ 2 + dy ^ 2 = ((r / (2 * t)) ^ 2 + r ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
      dsimp only [dx, dy]; ring
    rw [h1, hcs, mul_one]
    field_simp [ht_pos.ne']
    ring
  have hspeed : Real.sqrt (dx ^ 2 + dy ^ 2) = (r / (2 * t)) * Real.sqrt (1 + 4 * t ^ 2) := by
    rw [hspeed_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hspeed_pos : 0 < Real.sqrt (dx ^ 2 + dy ^ 2) := by
    rw [hspeed]; positivity
  have hcross : rearX t * dx + rearY t * dy = r ^ 2 / (2 * t) := by
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have h1 : rearX t * dx + rearY t * dy =
        (r ^ 2 / (2 * t)) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
      unfold rearX rearY; dsimp only [dx, dy, r]; ring
    rw [h1, hcs, mul_one]
  have hnorm_xy : rearX t ^ 2 + rearY t ^ 2 = r ^ 2 := by
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have h1 : rearX t ^ 2 + rearY t ^ 2 = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
      unfold rearX rearY; dsimp only [r]; ring
    rw [h1, hcs, mul_one]
  congr 1
  set sp := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hsp_sq : sp ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  have hexp : (rearX t + dx / sp) ^ 2 + (rearY t + dy / sp) ^ 2 =
      (rearX t ^ 2 + rearY t ^ 2) + 2 * (rearX t * dx + rearY t * dy) / sp +
      (dx ^ 2 + dy ^ 2) / sp ^ 2 := by
    field_simp [hspeed_pos.ne']
    ring
  rw [hexp, hnorm_xy, hcross, ← hsp_sq, div_self (pow_ne_zero 2 hspeed_pos.ne')]
  have h2r : 2 * r = Real.sqrt (2 * t / Real.pi) := by
    have hsq1 : (2 * r) ^ 2 = 2 * t / Real.pi := by
      calc (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        _ = 4 * (t / (2 * Real.pi)) := by rw [hr_sq]
        _ = 2 * t / Real.pi := by field_simp [hpi.ne']; ring
    rw [← hsq1, Real.sqrt_sq (by positivity)]
  have hterm : 2 * (r ^ 2 / (2 * t)) / sp = (2 * r) / Real.sqrt (1 + 4 * t ^ 2) := by
    have hsp_eq : sp = (r / (2 * t)) * Real.sqrt (1 + 4 * t ^ 2) := hspeed
    rw [hsp_eq]
    have hden_ne : Real.sqrt (1 + 4 * t ^ 2) ≠ 0 := by positivity
    field_simp [hr_pos.ne', ht_pos.ne', hden_ne]
  rw [hterm, h2r, hr_sq]
  ring

end OMA.P_arxiv_2503_11847

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main :=
  OMA.P_arxiv_2503_11847.solution
