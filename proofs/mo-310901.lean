import OMAStatements.S_mo_310901

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  constructor
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun z : ℤ => 2 * z) by
      intro a b h
      change 2 * a = 2 * b at h
      omega), Int.card_Icc]
    omega
  · intro z
    rw [abs_le, Finset.mem_Icc]
    omega
