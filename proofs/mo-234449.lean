import OMAStatements.S_mo_234449

namespace OMA.P_mo_234449

theorem solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht0 ht1
  have h1t : 0 < 1 - t := by linarith
  dsimp only
  have hv1 : Real.sqrt ((1 / (2 * t)) ^ 2) = 1 / (2 * t) := Real.sqrt_sq (by positivity)
  have hv2 : Real.sqrt (Real.sqrt ((1 - t) / t) ^ 2) = Real.sqrt ((1 - t) / t) :=
    Real.sqrt_sq (Real.sqrt_nonneg _)
  have hv3 : Real.sqrt ((2 * (1 - t)) ^ 2) = 2 * (1 - t) := Real.sqrt_sq (by positivity)
  have hstt : Real.sqrt (t * t) = t := Real.sqrt_mul_self ht0.le
  have hs11 : Real.sqrt ((1 - t) * (1 - t)) = 1 - t := Real.sqrt_mul_self h1t.le
  have hdt : t / t = 1 := div_self ht0.ne'
  have hd1t : (1 - t) / (1 - t) = 1 := div_self h1t.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hv1, hstt, hdt, Real.sqrt_one, one_mul]
    have hden : 1 + 1 / (2 * t) ≠ 0 := by positivity
    field_simp [ht0.ne', hden]
    ring
  · rw [hv2]
    have hmul : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
      rw [← Real.sqrt_mul (mul_nonneg h1t.le ht0.le)]
      have heq : (1 - t) * t * ((1 - t) / t) = (1 - t) * (1 - t) := by
        field_simp [ht0.ne']
      rw [heq, Real.sqrt_mul_self h1t.le]
    have hsq : Real.sqrt ((1 - t) / t) * Real.sqrt ((1 - t) / t) = (1 - t) / t :=
      Real.mul_self_sqrt (by positivity)
    rw [hmul, hsq]
    have hden : 1 + (1 - t) / t ≠ 0 := by positivity
    field_simp [ht0.ne', hden]
    ring
  · rw [hv3, hs11, hd1t, Real.sqrt_one, one_mul]
    have hden : 1 + 2 * (1 - t) ≠ 0 := by positivity
    field_simp [hden]
    ring

end OMA.P_mo_234449

theorem OMA.solution : type_of% @OMA.S_mo_234449.main :=
  OMA.P_mo_234449.solution
