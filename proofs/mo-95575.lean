import OMAStatements.S_mo_95575

open OMA.S_mo_95575 in
theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  constructor
  · intro h X Y Z _ hY _
    ext w
    simp only [setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y, _, rfl⟩, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, (h x y z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      obtain ⟨y, hy⟩ := hY
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, h x y z⟩
  · rintro ⟨s⟩
    refine ⟨Set.univ, ∅, Set.univ, ?_⟩
    intro heq
    have hmem : s * s ∈ setMul Set.univ Set.univ := ⟨s, trivial, s, trivial, rfl⟩
    rw [← heq] at hmem
    rcases hmem with ⟨_, ⟨_, _, _, hy, _⟩, _, _, _⟩
    exact hy
