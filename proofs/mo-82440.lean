import OMAStatements.S_mo_82440

/-! Choose a geometric progression in both rings and factor the difference of the cubes as a square.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_mo_82440.main := by
  constructor <;>
    refine ⟨fun n => 63 * (2 ^ n)^2, fun n => ⟨3969 * (2 ^ n)^3, by positivity, ?_⟩⟩ <;>
    simp only [pow_succ 2 n] <;> ring
