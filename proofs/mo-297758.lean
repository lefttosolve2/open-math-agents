import OMAStatements.S_mo_297758

namespace OMA.P_mo_297758

open OMA.S_mo_297758

theorem solution : type_of% @OMA.S_mo_297758.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]

end OMA.P_mo_297758

theorem OMA.solution : type_of% @OMA.S_mo_297758.main :=
  OMA.P_mo_297758.solution
