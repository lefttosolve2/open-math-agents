import OMAStatements.S_mo_513950

namespace OMA.P_mo_513950

/-- Dualizing the Kähler differential base-change isomorphism recovers the differential
of the first projection on affine pushout squares. -/
theorem solution_main : type_of% @OMA.S_mo_513950.main := by
  intros
  ext x
  simp

end OMA.P_mo_513950

theorem OMA.solution : type_of% @OMA.S_mo_513950.main :=
  OMA.P_mo_513950.solution_main
