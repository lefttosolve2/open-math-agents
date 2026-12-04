import OMAStatements.S_mo_201827

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  simp only [← le_sub_iff_add_le, abs_le]
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    constructor <;> linarith
  · rintro ⟨a1, a2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
