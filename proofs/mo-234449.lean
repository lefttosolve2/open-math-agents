import OMAStatements.S_mo_234449

-- Problem: mo-234449
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht ht1 v₁ v₂ v₃
  have h1t : 0 < 1 - t := by linarith
  have ht' := ht.ne'
  have s1 : Real.sqrt (t * t) = t := Real.sqrt_mul_self ht.le
  have s2 : Real.sqrt v₁ = 1 / (2 * t) := Real.sqrt_sq (by positivity)
  have s3 : Real.sqrt (t / t) = 1 := by rw [div_self ht.ne', Real.sqrt_one]
  have s4 : Real.sqrt v₂ = Real.sqrt ((1 - t) / t) := Real.sqrt_sq (Real.sqrt_nonneg _)
  have s5 : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [← Real.sqrt_mul (mul_nonneg h1t.le ht.le), show (1 - t) * t * ((1 - t) / t) = (1 - t) * (1 - t) by field_simp, Real.sqrt_mul_self h1t.le]
  have s6 : Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = (1 - t) / t := Real.mul_self_sqrt (div_nonneg h1t.le ht.le)
  have s7 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1t.le
  have s8 : Real.sqrt v₃ = 2 * (1 - t) := Real.sqrt_sq (by linarith)
  have s9 : Real.sqrt ((1 - t) / (1 - t)) = 1 := by rw [div_self h1t.ne', Real.sqrt_one]
  have hq := div_pos h1t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [s1, s2, s3, eq_div_iff (by positivity)]; field_simp <;> ring
  · rw [s4, s5, s6, eq_div_iff (by linarith : (0:ℝ) < 1 + (1 - t) / t).ne']; field_simp <;> ring
  · rw [s7, s8, s9, eq_div_iff (by linarith : (0:ℝ) < 1 + 1 * (2 * (1 - t))).ne']; ring
