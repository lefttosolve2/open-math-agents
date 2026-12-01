import OMAStatements.S_mo_46039

open OMA.S_mo_46039

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro p hp
    have h4 : (4 : ZMod 5) = -1 := by decide +kernel
    constructor
    · dsimp [onE, iMap] at hp ⊢
      calc
        (2 * p.2) ^ 2 = 4 * p.2 ^ 2 := by ring
        _ = -p.2 ^ 2 := by rw [h4]; simp
        _ = -(p.1 ^ 3 - p.1) := by rw [hp]
        _ = (-p.1) ^ 3 - (-p.1) := by ring
    · apply Prod.ext
      · simp [iMap]
      · show 2 * (2 * p.2) = -p.2
        calc
          2 * (2 * p.2) = 4 * p.2 := by ring
          _ = -p.2 := by rw [h4]; simp
  · decide +kernel
