import OMAStatements.S_mo_320282

theorem OMA.solution : type_of% @OMA.S_mo_320282.main := by
  intro n
  refine ⟨fun x => x+x, fun x y => x+y, ?_, ?_, ?_, ?_⟩
  · intro x y h
    change x+x = y+y at h
    have hz : (((2*n+1 : ℕ) : ZMod (2*n+1))) = 0 := ZMod.natCast_self _
    push_cast at hz
    calc
      x = ((n : ZMod (2*n+1))+1)*(x+x) := by linear_combination -x * hz
      _ = ((n : ZMod (2*n+1))+1)*(y+y) := by rw [h]
      _ = y := by linear_combination y * hz
  · exact add_comm
  · intro x y z hyz h
    exact hyz (add_left_cancel h)
  · intro x y hxy
    exact ⟨fun he => hxy (add_left_cancel he).symm, fun he => hxy (add_right_cancel he)⟩