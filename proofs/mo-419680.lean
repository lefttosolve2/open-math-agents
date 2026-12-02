import OMAStatements.S_mo_419680

theorem OMA.solution : type_of% @OMA.S_mo_419680.main := by
  refine ⟨?_, ?_, by decide⟩
  · intro x
    refine ⟨fun a b hab => add_left_cancel hab, fun y => ⟨y - x, by ring⟩⟩
  · intro x
    refine ⟨fun a b hab => ?_, fun y => ⟨3 * (y - x), ?_⟩⟩
    · have h1 : (2 : ZMod 5) * a = 2 * b := add_left_cancel hab
      have h2 : (3 : ZMod 5) * (2 * a) = 3 * (2 * b) := congrArg (3 * ·) h1
      have h32 : (3 : ZMod 5) * 2 = 1 := by decide
      simpa [← mul_assoc, h32] using h2
    · have h23 : (2 : ZMod 5) * 3 = 1 := by decide
      calc x + 2 * (3 * (y - x)) = x + (2 * 3) * (y - x) := by ring
        _ = x + 1 * (y - x) := by rw [h23]
        _ = y := by ring
