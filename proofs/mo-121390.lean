import OMAStatements.S_mo_121390

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
  classical
  intro m n C b
  constructor
  · rintro ⟨x, hx⟩ i hi
    obtain ⟨j, hC, hj⟩ := (hx i).2 hi
    refine ⟨j, hC, fun k hk => ?_⟩
    cases he : C k j
    · rfl
    · have hh := (hx k).1 ⟨j, he, hj⟩
      simp [hk] at hh
  · intro h
    refine ⟨fun j => decide (∀ k, b k = false → C k j = false), fun i => ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hcol⟩
      cases hb : b i
      · exact Bool.noConfusion (hj.symm.trans (hcol i hb))
      · rfl
    · exact h i
