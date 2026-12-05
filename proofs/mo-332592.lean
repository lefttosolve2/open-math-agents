import OMAStatements.S_mo_332592

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha ha' hε
  dsimp only
  have he : {x : ℝ | x ∈ Icc 0 1 ∧ ∃ y ∈ Icc 0 a, |x-y| ≤ ε} = Icc 0 (min 1 (a+ε)) := by
    ext x
    constructor
    · rintro ⟨⟨hx0,hx1⟩,y,⟨_,hya⟩, hy⟩
      exact ⟨hx0, le_min hx1 (by have := (abs_le.mp hy).2; linarith)⟩
    · rintro ⟨hx0, hx⟩
      have hh := le_min_iff.mp hx
      refine ⟨⟨hx0, hh.1⟩, min x a, ⟨le_min hx0 ha,min_le_right _ _⟩, ?_⟩
      rcases le_total x a with h|h
      · simp [min_eq_left h, hε]
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith [hh.2]
  rw [he, Real.volume_Icc, sub_zero]
  simp
