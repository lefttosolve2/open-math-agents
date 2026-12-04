import OMAStatements.S_mo_310901

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  constructor
  · rw [Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega), Int.card_Icc]
    omega
  · intro z
    rw [Finset.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> omega