import OMAStatements.S_mo_204275

namespace OMA.P_mo_204275

open OMA.S_mo_204275

theorem solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have hden : 0 < 1 + s ^ 2 + t ^ 2 := by positivity
  have hw1 : 1 + w s t = 2 / (1 + s ^ 2 + t ^ 2) := by
    dsimp only [w]
    field_simp [hden.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [u, v, w]
    field_simp [hden.ne']
    ring
  · rw [hw1]
    dsimp only [u]
    field_simp [hden.ne']
  · rw [hw1]
    dsimp only [v]
    field_simp [hden.ne']

end OMA.P_mo_204275

theorem OMA.solution : type_of% @OMA.S_mo_204275.main :=
  OMA.P_mo_204275.solution
