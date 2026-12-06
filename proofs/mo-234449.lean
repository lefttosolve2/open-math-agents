import OMAStatements.S_mo_234449

namespace OMA.P_mo_234449

/-- Verifies the continuous 1-parameter family `a₁ = a₂ = a₃ = t` for `0 < t < 1`. -/
theorem solution_main : type_of% @OMA.S_mo_234449.main := by
  intro t ht0 ht1
  dsimp only
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsq1 : Real.sqrt (t * t) = t := Real.sqrt_mul_self ht0.le
  have hsv1 : Real.sqrt ((1 / (2 * t)) ^ 2) = 1 / (2 * t) :=
    Real.sqrt_sq (by positivity)
  have hss1 : Real.sqrt (t / t) = 1 := by
    rw [div_self ht0.ne', Real.sqrt_one]
  have hsv2 : (Real.sqrt ((1 - t) / t)) ^ 2 = (1 - t) / t :=
    Real.sq_sqrt (by positivity)
  have hsprod2 : Real.sqrt ((1 - t) * t) * Real.sqrt ((Real.sqrt ((1 - t) / t)) ^ 2) = 1 - t := by
    rw [hsv2, ← Real.sqrt_mul (by positivity)]
    have hmul : (1 - t) * t * ((1 - t) / t) = (1 - t) * (1 - t) := by
      field_simp [ht0.ne']
    rw [hmul, Real.sqrt_mul_self h1t.le]
  have hsden2 : Real.sqrt ((1 - t) / t) * Real.sqrt ((Real.sqrt ((1 - t) / t)) ^ 2) = (1 - t) / t := by
    rw [hsv2, Real.mul_self_sqrt (by positivity)]
  have hsq3 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1t.le
  have hsv3 : Real.sqrt ((2 * (1 - t)) ^ 2) = 2 * (1 - t) :=
    Real.sqrt_sq (by positivity)
  have hss3 : Real.sqrt ((1 - t) / (1 - t)) = 1 := by
    rw [div_self h1t.ne', Real.sqrt_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq1, hsv1, hss1, eq_div_iff (by positivity)]
    field_simp [ht0.ne']
    ring
  · rw [hsprod2, hsden2, eq_div_iff (by positivity)]
    field_simp [ht0.ne']
    ring
  · rw [hsq3, hsv3, hss3, eq_div_iff (by positivity)]
    ring

end OMA.P_mo_234449

theorem OMA.solution : type_of% @OMA.S_mo_234449.main :=
  OMA.P_mo_234449.solution_main
