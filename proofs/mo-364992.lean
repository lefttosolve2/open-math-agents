import OMAStatements.S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hradpos : 0 < 1-d^2/4 := by nlinarith [mul_pos (show 0 < 2-d by linarith) (show 0 < 2+d by linarith)]
  have hrad : 0 ≤ 1-d^2/4 := le_of_lt hradpos
  have hsq : (Real.sqrt (1-d^2/4))^2 = 1-d^2/4 := Real.sq_sqrt hrad
  refine ⟨Real.sqrt_pos.2 hradpos, ?_⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    have hx : x=d/2 := by nlinarith
    refine ⟨hx, ?_⟩
    have hp : (y-Real.sqrt (1-d^2/4))*(y+Real.sqrt (1-d^2/4))=0 := by rw [hx] at h₁; nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · left; linarith
    · right; linarith
  · rintro ⟨rfl, h | h⟩ <;> rw [h] <;> constructor <;> nlinarith