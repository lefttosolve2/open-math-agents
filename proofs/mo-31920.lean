import OMAStatements.S_mo_31920
import Mathlib

/-!
# Proof of mo-31920

Proves the four properties of the latitude curve `t ↦ ![r * cos t, r * sin t, h]` on
the unit sphere (`r^2 + h^2 = 1`, `r > 0`): unit norm, `2π`-periodicity, speed squared
equal to `r^2`, and squared geodesic curvature `sqNorm (tangentAcceleration r h t) / r^4 = h^2 / r^2`.
-/

open OMA.S_mo_31920

theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have hr0 : r ≠ 0 := hr.ne'
  have hcos : ∀ s : ℝ, HasDerivAt (fun u => r * Real.cos u) (-r * Real.sin s) s := fun s => by
    have hc := (Real.hasDerivAt_cos s).const_mul r
    rwa [mul_neg, ← neg_mul] at hc
  have hsin : ∀ s : ℝ, HasDerivAt (fun u => r * Real.sin u) (r * Real.cos s) s := fun s =>
    (Real.hasDerivAt_sin s).const_mul r
  have hd0 : (fun s => deriv (fun u => latitude r h u 0) s) = fun s => -r * Real.sin s := by
    ext s
    exact (hcos s).deriv
  have hd1 : (fun s => deriv (fun u => latitude r h u 1) s) = fun s => r * Real.cos s := by
    ext s
    exact (hsin s).deriv
  have hd2 : (fun s => deriv (fun u => latitude r h u 2) s) = fun _ => (0 : ℝ) := by
    ext s
    exact (hasDerivAt_const s h).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 + h ^ 2 = 1
    calc
      (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 + h ^ 2
          = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) + h ^ 2 := by ring
      _ = r ^ 2 * 1 + h ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by linarith
  · ext i
    fin_cases i <;> simp [latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [sqNorm]
    rw [congrFun hd0 t, congrFun hd1 t, congrFun hd2 t]
    calc
      (-r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 + 0 ^ 2
          = r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = r ^ 2 := mul_one _
  · have hdd0 : deriv (fun s => deriv (fun u => latitude r h u 0) s) t = -r * Real.cos t := by
      rw [hd0]
      have h1 := (Real.hasDerivAt_sin t).const_mul (-r)
      exact h1.deriv
    have hdd1 : deriv (fun s => deriv (fun u => latitude r h u 1) s) t = -r * Real.sin t := by
      rw [hd1]
      have h1 := (Real.hasDerivAt_cos t).const_mul r
      convert h1.deriv using 1
      ring
    have hdd2 : deriv (fun s => deriv (fun u => latitude r h u 2) s) t = 0 := by
      rw [hd2]
      exact (hasDerivAt_const t (0 : ℝ)).deriv
    simp only [sqNorm, tangentAcceleration]
    rw [hdd0, hdd1, hdd2]
    change ((-r * Real.cos t + r ^ 2 * (r * Real.cos t)) ^ 2 +
        (-r * Real.sin t + r ^ 2 * (r * Real.sin t)) ^ 2 + (0 + r ^ 2 * h) ^ 2) / r ^ 4 =
      h ^ 2 / r ^ 2
    have hnum : (-r * Real.cos t + r ^ 2 * (r * Real.cos t)) ^ 2 +
        (-r * Real.sin t + r ^ 2 * (r * Real.sin t)) ^ 2 + (0 + r ^ 2 * h) ^ 2 =
        r ^ 2 * (r ^ 2 - 1) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) + r ^ 4 * h ^ 2 := by
      ring
    rw [hnum, Real.cos_sq_add_sin_sq]
    have hr2_sub : r ^ 2 - 1 = -h ^ 2 := by linarith
    rw [hr2_sub]
    have hfinal : r ^ 2 * (-h ^ 2) ^ 2 * 1 + r ^ 4 * h ^ 2 = r ^ 2 * h ^ 2 * (h ^ 2 + r ^ 2) := by
      ring
    rw [hfinal, show h ^ 2 + r ^ 2 = 1 by linarith]
    field_simp [hr0]
