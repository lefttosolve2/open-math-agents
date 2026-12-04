import OMAStatements.S_mo_440773

namespace OMA.P_mo_440773

open OMA.S_mo_440773

theorem solution : ∀ (X : Type) [TopologicalSpace X] [Finite (ConnectedComponents X)]
    (f : X → ℝ),
    (∀ x y, x ∈ connectedComponent y → f x = f y) → (Set.range f).Finite := by
  intro X _ _ f hf
  let g : ConnectedComponents X → ℝ :=
    Quot.lift f fun x y hxy => hf x y (connectedComponent_eq_iff_mem.mp hxy)
  have hrange : Set.range f = Set.range g := by
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨ConnectedComponents.mk x, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨x, rfl⟩
  rw [hrange]
  exact Set.finite_range g

end OMA.P_mo_440773

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := OMA.P_mo_440773.solution
