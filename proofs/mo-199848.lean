import OMAStatements.S_mo_199848

namespace OMA.P_mo_199848

open OMA.S_mo_199848

theorem solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [u], ?_, ?_⟩
  · simpa [u] using ((hasDerivAt_id t).const_mul (s * Real.sqrt (1 + p ^ 2))).const_add (p * x + b)
  · simpa [u] using (((hasDerivAt_id x).const_mul p).add_const b).add_const
      (s * Real.sqrt (1 + p ^ 2) * t)

end OMA.P_mo_199848

theorem OMA.solution : type_of% @OMA.S_mo_199848.main :=
  OMA.P_mo_199848.solution
