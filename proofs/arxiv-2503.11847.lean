import OMAStatements.S_arxiv_2503_11847
import Mathlib

-- Proof of pending statement arxiv-2503.11847 (pull request 145744), verified faithful against
-- Stan Wagon, A Spiral Bicycle Track that Can Be Traced by a Unicycle, formula for R_0 before Theorem 1.

open OMA.S_arxiv_2503_11847

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  set r := rearRadius t with hr_def
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hdr : HasDerivAt rearRadius (1 / (4 * Real.pi * r)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const (2 * Real.pi)
    have h2 := h1.sqrt (by positivity : t / (2 * Real.pi) ≠ 0)
    refine h2.congr_deriv ?_
    change (1 / (2 * Real.pi)) / (2 * r) = 1 / (4 * Real.pi * r)
    field_simp [hpi.ne', hr_pos.ne']
    ring
  have hdx : deriv rearX t = 1 / (4 * Real.pi * r) * Real.cos t - r * Real.sin t := by
    have h := hdr.mul (Real.hasDerivAt_cos t)
    rw [show rearX = rearRadius * Real.cos from rfl, h.deriv]
    ring
  have hdy : deriv rearY t = 1 / (4 * Real.pi * r) * Real.sin t + r * Real.cos t := by
    have h := hdr.mul (Real.hasDerivAt_sin t)
    rw [show rearY = rearRadius * Real.sin from rfl, h.deriv]
  unfold frontRadius
  dsimp only
  set dx := deriv rearX t
  set dy := deriv rearY t
  set speed := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hspeed_sq : dx ^ 2 + dy ^ 2 = (1 + 4 * t ^ 2) / (8 * Real.pi * t) := by
    rw [hdx, hdy]
    have h1 : (1 / (4 * Real.pi * r) * Real.cos t - r * Real.sin t) ^ 2 +
        (1 / (4 * Real.pi * r) * Real.sin t + r * Real.cos t) ^ 2 =
        (1 / (4 * Real.pi * r) ^ 2 + r ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h1, hsc, mul_one]
    have hmul : (4 * Real.pi * r) ^ 2 = 8 * Real.pi * t := by
      have : (4 * Real.pi * r) ^ 2 = 16 * Real.pi ^ 2 * r ^ 2 := by ring
      rw [this, hr_sq]
      field_simp [hpi.ne']
      ring
    rw [hmul, hr_sq]
    field_simp [hpi.ne', ht_pos.ne']
    ring
  have hspeed_pos : 0 < speed := by
    dsimp only [speed]
    rw [hspeed_sq]
    exact Real.sqrt_pos.mpr (by positivity)
  have hspeed_val : speed = Real.sqrt (1 + 4 * t ^ 2) / Real.sqrt (8 * Real.pi * t) := by
    dsimp only [speed]
    rw [hspeed_sq, Real.sqrt_div (by positivity)]
  have hdot : rearX t * dx + rearY t * dy = 1 / (4 * Real.pi) := by
    unfold rearX rearY
    rw [hdx, hdy]
    have h1 : r * Real.cos t * (1 / (4 * Real.pi * r) * Real.cos t - r * Real.sin t) +
        r * Real.sin t * (1 / (4 * Real.pi * r) * Real.sin t + r * Real.cos t) =
        r * (1 / (4 * Real.pi * r)) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [← hr_def, h1, hsc, mul_one]
    field_simp [hpi.ne', hr_pos.ne']
  have hrear_sq : rearX t ^ 2 + rearY t ^ 2 = t / (2 * Real.pi) := by
    unfold rearX rearY
    rw [← hr_def]
    have h1 : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h1, hsc, mul_one, hr_sq]
  congr 1
  have hexp : (rearX t + dx / speed) ^ 2 + (rearY t + dy / speed) ^ 2 =
      (rearX t ^ 2 + rearY t ^ 2) + 2 * (rearX t * dx + rearY t * dy) / speed +
      (dx ^ 2 + dy ^ 2) / speed ^ 2 := by
    field_simp [hspeed_pos.ne']
    ring
  have hsp2 : speed ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by rw [hspeed_sq]; positivity)
  have hsp2_ne : dx ^ 2 + dy ^ 2 ≠ 0 := by rw [hspeed_sq]; positivity
  rw [hexp, hrear_sq, hdot, hsp2, div_self hsp2_ne, hspeed_val]
  have hrad_eq : 2 * (1 / (4 * Real.pi)) / (Real.sqrt (1 + 4 * t ^ 2) / Real.sqrt (8 * Real.pi * t)) =
      Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) := by
    have h8 : Real.sqrt (8 * Real.pi * t) = 2 * Real.pi * Real.sqrt (2 * t / Real.pi) := by
      have h1 : 8 * Real.pi * t = (2 * Real.pi) ^ 2 * (2 * t / Real.pi) := by
        field_simp [hpi.ne']; ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h14 : Real.sqrt (1 + 4 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [h8]
    field_simp [hpi.ne', h14]
    ring
  rw [hrad_eq]
  ring
