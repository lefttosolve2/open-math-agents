import OMAStatements.S_mo_432121

namespace OMA.P_mo_432121

open OMA.S_mo_432121

theorem solution : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
    IsUnit M → 0 < M.det → M.det = 1 := by
  intro M hM hpos
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rcases Int.isUnit_iff.mp hu with h1 | h2 <;> omega

end OMA.P_mo_432121

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := OMA.P_mo_432121.solution
