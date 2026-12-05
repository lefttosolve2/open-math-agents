import OMAStatements.S_mo_310901

-- Problem: mo-310901
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  constructor
  · rw [Finset.card_image_of_injective _ (fun a b h => by omega), Int.card_Icc]
    omega
  · intro z
    rw [Finset.mem_Icc, abs_le]
    constructor
    · intro h
      constructor <;> omega
    · intro h
      constructor <;> omega
