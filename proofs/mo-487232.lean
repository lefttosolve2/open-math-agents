import OMAStatements.S_mo_487232

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ := fun x => (x, u x)
  have hrange : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} = f '' Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, true_and, f, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨x, rfl, h.symm⟩
    · rintro ⟨x', rfl, rfl⟩; rfl
  rw [hrange]
  exact isPathConnected_univ.image (continuous_id.prodMk hu)
