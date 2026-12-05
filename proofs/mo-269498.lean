import OMAStatements.S_mo_269498

namespace OMA.P_mo_269498

theorem solution : type_of% @OMA.S_mo_269498.main := by
  refine ⟨by simp, by simp [Matrix.trace, Matrix.diag], fun n => by simp⟩

end OMA.P_mo_269498

theorem OMA.solution : type_of% @OMA.S_mo_269498.main :=
  OMA.P_mo_269498.solution
