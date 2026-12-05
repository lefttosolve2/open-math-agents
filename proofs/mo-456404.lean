import OMAStatements.S_mo_456404

namespace OMA.P_mo_456404

open OMA.S_mo_456404

theorem solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pairing, reflect]; ring
  · rcases x with ⟨a, b, c⟩; simp [reflect]
  · simp [pairing]
  · simp [pairing, reflect]
  · simp [pairing, reflect]

end OMA.P_mo_456404

theorem OMA.solution : type_of% @OMA.S_mo_456404.main :=
  OMA.P_mo_456404.solution
