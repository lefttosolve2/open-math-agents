import OMAStatements.S_mo_234449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht0 ht1
  have h1t : 0 < 1 - t := by linarith
  have htne : t ≠ 0 := ne_of_gt ht0
  have h1tne : 1 - t ≠ 0 := ne_of_gt h1t
  dsimp only
  have e1 : Real.sqrt (t * t) = t := Real.sqrt_mul_self ht0.le
  have e2 : Real.sqrt ((1 / (2 * t)) ^ 2) = 1 / (2 * t) := Real.sqrt_sq (by positivity)
  have e3 : Real.sqrt (t / t) = 1 := by rw [div_self htne, Real.sqrt_one]
  have e4 : Real.sqrt ((Real.sqrt ((1 - t) / t)) ^ 2) = Real.sqrt ((1 - t) / t) :=
    Real.sqrt_sq (Real.sqrt_nonneg _)
  have hq : 0 ≤ (1 - t) / t := div_nonneg h1t.le ht0.le
  have e5 : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [← Real.sqrt_mul (mul_nonneg h1t.le ht0.le)]
    have h : (1 - t) * t * ((1 - t) / t) = (1 - t) ^ 2 := by
      field_simp
    rw [h, Real.sqrt_sq h1t.le]
  have e6 : Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = (1 - t) / t :=
    Real.mul_self_sqrt hq
  have e7 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1t.le
  have e8 : Real.sqrt ((2 * (1 - t)) ^ 2) = 2 * (1 - t) := Real.sqrt_sq (by linarith)
  have e9 : Real.sqrt ((1 - t) / (1 - t)) = 1 := by rw [div_self h1tne, Real.sqrt_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, e3]
    have h : t * (1 / (2 * t)) = 1 / 2 := by
      field_simp
    have hd : (0:ℝ) < 1 + 1 * (1 / (2 * t)) := by positivity
    rw [h, eq_div_iff hd.ne']
    have h2 : t * (1 + 1 * (1 / (2 * t))) = t + t * (1 / (2 * t)) := by ring
    rw [h2, h]
    ring
  · rw [e4, e5, e6]
    have hd : (0:ℝ) < 1 + (1 - t) / t := by positivity
    rw [eq_div_iff hd.ne']
    have h2 : t * (1 + (1 - t) / t) = t + t * ((1 - t) / t) := by ring
    have h3 : t * ((1 - t) / t) = 1 - t := by
      field_simp
    rw [h2, h3]
    ring
  · rw [e7, e8, e9]
    rw [eq_div_iff (by linarith)]
    ring
