import OMAStatements.S_mo_421176

-- Credit: @Oceanswave
/-! Direct proof of `mo-421176`: the telescoping identity `(a - b) + (b - c) = a - c` and the
explicit section `(a, b, c) = (x + y, y, 0)` on the complex plane `x + y = z`. -/

theorem OMA.solution : type_of% @OMA.S_mo_421176.main := by
  refine ⟨fun a b c => by ring, fun x y z h => ⟨x + y, y, 0, by ring, by ring, ?_⟩⟩
  rw [sub_zero, h]
