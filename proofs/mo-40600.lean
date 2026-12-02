import OMAStatements.S_mo_40600
import Mathlib
def OMA.S_mo_40600.myR : Fin 10 → Fin 10 → Bool :=
  ![![true, true, true, true, true, true, true, true, true, true], ![false, true, false, false, false, false, false, false, false, false], ![false, true, true, false, true, true, true, true, true, false], ![false, true, false, true, false, false, true, true, false, false], ![false, true, false, false, true, false, true, false, true, false], ![false, true, false, false, false, true, false, true, true, false], ![false, true, false, false, false, false, true, false, false, false], ![false, true, false, false, false, false, false, true, false, false], ![false, true, false, false, false, false, false, false, true, false], ![false, true, false, true, false, true, true, true, true, true]]

def OMA.S_mo_40600.myRank : Fin 10 → ℕ := ![0, 4, 1, 2, 2, 2, 3, 3, 3, 1]

theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨OMA.S_mo_40600.myR, OMA.S_mo_40600.myRank, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨9, 2, ?_⟩⟩
  all_goals (simp only [OMA.S_mo_40600.Covers, OMA.S_mo_40600.Vertex])
  all_goals decide

