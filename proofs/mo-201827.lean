import OMAStatements.S_mo_201827

namespace OMA.P_mo_201827

theorem solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  simp only [← le_sub_iff_add_le, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end OMA.P_mo_201827

theorem OMA.solution : type_of% @OMA.S_mo_201827.main :=
  OMA.P_mo_201827.solution
