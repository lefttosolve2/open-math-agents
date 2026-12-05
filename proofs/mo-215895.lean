import OMAStatements.S_mo_215895

namespace OMA.P_mo_215895

theorem solution : type_of% @OMA.S_mo_215895.main := by
  intro edges hedges
  refine ⟨fun i => i % 2, fun i => by dsimp only; omega, fun e he => ?_⟩
  obtain ⟨i, rfl⟩ := hedges e he
  exact ⟨i, by simp, i + 1, by simp, by dsimp only; omega⟩

end OMA.P_mo_215895

theorem OMA.solution : type_of% @OMA.S_mo_215895.main :=
  OMA.P_mo_215895.solution
