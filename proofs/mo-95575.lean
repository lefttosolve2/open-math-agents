import OMAStatements.S_mo_95575

-- XYZ ⊆ XZ by xyz = xz; XZ ⊆ XYZ by inserting some y ∈ Y. With Y = ∅, XYZ = ∅ but univ·univ ≠ ∅.

open OMA.S_mo_95575 in
theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  refine ⟨fun hS X Y Z _ hY _ => ?_, fun ⟨s⟩ => ⟨Set.univ, ∅, Set.univ, ?_⟩⟩
  · obtain ⟨y, hy⟩ := hY
    ext w
    simp only [setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y', _, rfl⟩, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, (hS x y' z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, hS x y z⟩
  · intro h
    have hm : s * s ∈ setMul (Set.univ : Set S) Set.univ :=
      ⟨s, Set.mem_univ s, s, Set.mem_univ s, rfl⟩
    rw [← h] at hm
    simp [setMul] at hm
