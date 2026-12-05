import OMAStatements.S_arxiv_2003_14199

open OMA.S_arxiv_2003_14199

-- Katriniok, §4.1: every feasible pair is uniquely (x, positions x).
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14199.main := by
  intro A N box pred distance localCost
  dsimp only
  intro x
  refine ⟨rfl, ?_⟩
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨⟨hx, rfl⟩, isMinOn_iff.mpr ?_⟩
    rintro ⟨y,z⟩ ⟨hy, hz⟩
    change positions y = z at hz
    subst z
    exact isMinOn_iff.mp hmin y hy
  · rintro ⟨⟨hx, _⟩, hmin⟩
    refine ⟨hx, isMinOn_iff.mpr (fun y hy => ?_)⟩
    exact isMinOn_iff.mp hmin (y, positions y) ⟨hy,rfl⟩
