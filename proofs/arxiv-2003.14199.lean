import OMAStatements.S_arxiv_2003_14199

open OMA.S_arxiv_2003_14199

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred distance localCost
  dsimp only
  intro x
  refine ⟨rfl, ?_⟩
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, isMinOn_iff.mpr ?_⟩
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    change positions y = z at hz
    subst z
    exact isMinOn_iff.mp hmin y hy
  · rintro ⟨hx, hmin⟩
    refine ⟨hx.1, isMinOn_iff.mpr ?_⟩
    intro y hy
    exact isMinOn_iff.mp hmin (y, positions y) ⟨hy, rfl⟩
