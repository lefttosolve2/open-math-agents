import OMAStatements.S_mse_3626640

/-! Each of the five listed Fermat-Catalan solutions is checked by direct
arithmetic: positivity, pairwise coprimality of the bases, the cleared
reciprocal-exponent bound, and the defining identity. -/

open OMA.S_mse_3626640

theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [IsSolution] <;>
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by decide, by decide, by decide, by norm_num, by norm_num⟩
