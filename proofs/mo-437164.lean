import OMAStatements.S_mo_437164
import Mathlib.LinearAlgebra.JordanChevalley

namespace OMA.P_mo_437164

/-- Jordan-Chevalley decomposition of a linear endomorphism of `ℂⁿ`, proved via
`Module.End.exists_isNilpotent_isSemisimple` since `ℂ` is a perfect field (characteristic zero)
and `Fin n → ℂ` is finite-dimensional over `ℂ`. -/
theorem solution_main : type_of% @OMA.S_mo_437164.main := by
  intro n f
  exact Module.End.exists_isNilpotent_isSemisimple

end OMA.P_mo_437164

theorem OMA.solution : type_of% @OMA.S_mo_437164.main :=
  OMA.P_mo_437164.solution_main
