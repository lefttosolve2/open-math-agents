import OMAStatements.S_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hd d lo hi
  have hd2 : d ^ 2 = 1 - 4*p*q*s^2 := Real.sq_sqrt hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hqs' : 2*q*s ≠ 0 := by
    have : 0 < 2*q*s := by linarith
    exact this.ne'
  have h4 : 4*q*s ≠ 0 := by
    have : 0 < 4*q*s := by linarith
    exact this.ne'
  have hlo : lo * (2*q*s) = 1 - d := div_mul_cancel₀ (1 - d) hqs'
  have hhi : hi * (2*q*s) = 1 + d := div_mul_cancel₀ (1 + d) hqs'
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ h4
    linear_combination (2*d - (lo*(2*q*s) - (1-d))) * hlo - hd2
  · apply mul_left_cancel₀ h4
    linear_combination (-2*d - (hi*(2*q*s) - (1+d))) * hhi - hd2
  · have hpos : 0 < 2*q*s := by linarith
    have : lo * (2*q*s) ≤ hi * (2*q*s) := by rw [hlo, hhi]; linarith
    exact le_of_mul_le_mul_right this hpos
