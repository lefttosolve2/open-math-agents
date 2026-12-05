import OMAStatements.S_mo_298209

namespace OMA.P_mo_298209

theorem solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab
  dsimp only
  have heq : (w * a + (1 - w) * b) * (t - (w * a + (1 - w) * b) / 2) -
      (w * (a * (t - a / 2)) + (1 - w) * (b * (t - b / 2))) =
      w * (1 - w) * (a - b) ^ 2 / 2 := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1w : 0 < 1 - w := by linarith
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  positivity

end OMA.P_mo_298209

theorem OMA.solution : type_of% @OMA.S_mo_298209.main :=
  OMA.P_mo_298209.solution
