import OMAReductions.R_oeis_a237721_R1_H1_R1
import Mathlib

-- Step oeis-a237721.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a237721.R1.H1.R1.
-- Glue step: the squared inequality implies the original one, by taking square roots.

open Filter

namespace OMA.P237721

theorem g237721 (f : ℝ → ℝ) :
    (∀ z : ℝ, 73.2 ≤ z → 64 * Real.pi ^ 2 * (f z - z) ^ 2 < z * (Real.log z) ^ 4) →
    (∀ z : ℝ, 73.2 ≤ z → |f z - z| < Real.sqrt z * (Real.log z) ^ 2 / (8 * Real.pi)) := by
  intro h z hz
  have hpi : 0 < Real.pi := Real.pi_pos
  have h8 : 0 < 8 * Real.pi := by positivity
  rw [lt_div_iff₀ h8]
  have hz0 : 0 ≤ z := by linarith
  have hsq : (Real.sqrt z * Real.log z ^ 2) ^ 2 = z * Real.log z ^ 4 := by
    rw [mul_pow, Real.sq_sqrt hz0]; ring
  have hrhs : 0 ≤ Real.sqrt z * Real.log z ^ 2 := by positivity
  have hlhs : (|f z - z| * (8 * Real.pi)) ^ 2 = 64 * Real.pi ^ 2 * (f z - z) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have h1 := h z hz
  rw [← hlhs, ← hsq] at h1
  exact lt_of_pow_lt_pow_left₀ 2 hrhs h1

end OMA.P237721

theorem OMA.solution : OMA.R_oeis_a237721_R1_H1_R1.H1 := by
  intro h
  exact OMA.P237721.g237721 Chebyshev.psi h
