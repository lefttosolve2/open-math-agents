import OMAStatements.S_mo_234449
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht ht1 v1 v2 v3
  have h1t : 0 < 1 - t := by linarith
  have htne : t ≠ 0 := ht.ne'
  have e1 : Real.sqrt v1 = 1/(2*t) := Real.sqrt_sq (by positivity)
  have e2 : Real.sqrt v2 = Real.sqrt ((1-t)/t) := Real.sqrt_sq (Real.sqrt_nonneg _)
  have e3 : Real.sqrt v3 = 2*(1-t) := Real.sqrt_sq (by positivity)
  have stt : Real.sqrt (t*t) = t := Real.sqrt_mul_self ht.le
  have st1 : Real.sqrt (t/t) = 1 := by rw [div_self ht.ne', Real.sqrt_one]
  have s11 : Real.sqrt ((1-t)/(1-t)) = 1 := by rw [div_self h1t.ne', Real.sqrt_one]
  have s1t : Real.sqrt ((1-t)*(1-t)) = 1 - t := Real.sqrt_mul_self h1t.le
  have hsq : Real.sqrt ((1-t)/t) ^ 2 = (1-t)/t := Real.sq_sqrt (div_pos h1t ht).le
  have prod : Real.sqrt ((1-t)*t) * Real.sqrt ((1-t)/t) = 1 - t := by
    rw [← Real.sqrt_mul (mul_pos h1t ht).le, show (1-t)*t*((1-t)/t) = (1-t)*(1-t) by field_simp <;> ring, s1t]
  refine ⟨?_, ?_, ?_⟩
  · rw [stt, st1, e1, eq_div_iff (by positivity)]; field_simp <;> ring
  · rw [e2, prod, ← pow_two, hsq, eq_div_iff (ne_of_gt (by have := div_pos h1t ht; linarith))]
    field_simp <;> ring
  · rw [s1t, s11, e3, eq_div_iff (ne_of_gt (by linarith))]; ring
