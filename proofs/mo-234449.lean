import OMAStatements.S_mo_234449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht0 ht1
  have h1t : 0 < 1 - t := by linarith
  have e1 : Real.sqrt (t * t) = t := Real.sqrt_mul_self ht0.le
  have e2 : Real.sqrt (t / t) = 1 := by rw [div_self ht0.ne', Real.sqrt_one]
  have e3 : Real.sqrt ((1 / (2 * t)) ^ 2) = 1 / (2 * t) := Real.sqrt_sq (by positivity)
  have hq : 0 ≤ (1 - t) / t := by positivity
  have e4 : Real.sqrt ((Real.sqrt ((1 - t) / t)) ^ 2) = Real.sqrt ((1 - t) / t) :=
    Real.sqrt_sq (Real.sqrt_nonneg _)
  have e5 : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (1 - t) * t * ((1 - t) / t) = (1 - t) * (1 - t) := by field_simp
    rw [this, Real.sqrt_mul_self h1t.le]
  have e6 : Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = (1 - t) / t :=
    Real.mul_self_sqrt hq
  have e7 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1t.le
  have e8 : Real.sqrt ((1 - t) / (1 - t)) = 1 := by rw [div_self h1t.ne', Real.sqrt_one]
  have e9 : Real.sqrt ((2 * (1 - t)) ^ 2) = 2 * (1 - t) := Real.sqrt_sq (by positivity)
  simp only []
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, e3]
    field_simp
    ring
  · rw [e4, e5, e6]
    field_simp
    ring
  · rw [e7, e8, e9]
    have : (0:ℝ) < 1 + 1 * (2 * (1 - t)) := by linarith
    rw [eq_div_iff this.ne']
    ring
