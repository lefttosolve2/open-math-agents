import OMAStatements.S_mo_128231

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c hφ hI hbound x y hsharp
  apply le_antisymm (hφ x y)
  have h := hbound (φ x) (φ y)
  rw [hI x, hI y] at h
  have he : |(I x + c) - (I y + c)| = |I x - I y| := by
    congr 1
    ring
  rw [he, hsharp] at h
  exact h