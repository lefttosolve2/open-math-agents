import OMAStatements.S_wp_babai_s_problem

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  have hcard : S.card = T.card := by
    let g : Fin 5 ≃ Fin 5 := f.trans (Equiv.subRight (f 0))
    have hmem : ∀ x : Fin 5, x ∈ S ↔ g x ∈ T := by
      intro x
      have := hf 0 x
      simpa [g] using this
    have hEq : T = S.map g.toEmbedding := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro hy
        exact ⟨g.symm y, (hmem (g.symm y)).mpr (by simpa using hy), g.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hmem x).mp hx
    rw [hEq, Finset.card_map]
  have hS_cases : S = ∅ ∨ S = {1, 4} ∨ S = {2, 3} ∨ S = {1, 2, 3, 4} := by
    have h14 : (1 : Fin 5) ∈ S ↔ (4 : Fin 5) ∈ S := sS 1
    have h23 : (2 : Fin 5) ∈ S ↔ (3 : Fin 5) ∈ S := sS 2
    by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S
    · right; right; right; ext x; fin_cases x <;> simp [hS, h1, h2, h14.mp h1, h23.mp h2]
    · right; left; ext x; fin_cases x <;> simp [hS, h1, h2, h14.mp h1, mt h23.mpr h2]
    · right; right; left; ext x; fin_cases x <;> simp [hS, h1, h2, mt h14.mpr h1, h23.mp h2]
    · left; ext x; fin_cases x <;> simp [hS, h1, h2, mt h14.mpr h1, mt h23.mpr h2]
  have hT_cases : T = ∅ ∨ T = {1, 4} ∨ T = {2, 3} ∨ T = {1, 2, 3, 4} := by
    have h14 : (1 : Fin 5) ∈ T ↔ (4 : Fin 5) ∈ T := sT 1
    have h23 : (2 : Fin 5) ∈ T ↔ (3 : Fin 5) ∈ T := sT 2
    by_cases h1 : (1 : Fin 5) ∈ T <;> by_cases h2 : (2 : Fin 5) ∈ T
    · right; right; right; ext x; fin_cases x <;> simp [hT, h1, h2, h14.mp h1, h23.mp h2]
    · right; left; ext x; fin_cases x <;> simp [hT, h1, h2, h14.mp h1, mt h23.mpr h2]
    · right; right; left; ext x; fin_cases x <;> simp [hT, h1, h2, mt h14.mpr h1, h23.mp h2]
    · left; ext x; fin_cases x <;> simp [hT, h1, h2, mt h14.mpr h1, mt h23.mpr h2]
  rcases hS_cases with rfl | rfl | rfl | rfl <;> rcases hT_cases with rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exfalso; revert hcard; decide
  · exfalso; revert hcard; decide
  · exfalso; revert hcard; decide
  · exfalso; revert hcard; decide
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exfalso; revert hcard; decide
  · exfalso; revert hcard; decide
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exfalso; revert hcard; decide
  · exfalso; revert hcard; decide
  · exfalso; revert hcard; decide
  · exfalso; revert hcard; decide
  · exact ⟨1, by decide, by decide⟩
