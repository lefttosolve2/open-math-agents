import OMAStatements.S_mo_186534

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L hl hu
  have h : OMA.S_mo_186534.eligible L = Set.Ico 0 (L - 2) ∪ Set.Ioc 1 (L - 1) := by
    ext x
    change (0 ≤ x ∧ x ≤ L - 1) ∧
      (∃ y, (0 ≤ y ∧ y ≤ L - 1) ∧ (y + 1 < x ∨ x + 1 < y)) ↔
      (0 ≤ x ∧ x < L - 2) ∨ (1 < x ∧ x ≤ L - 1)
    constructor
    · rintro ⟨hx, y, hy, hxy | hxy⟩
      · exact Or.inr ⟨by linarith [hy.1], hx.2⟩
      · exact Or.inl ⟨hx.1, by linarith [hy.2]⟩
    · rintro (hx | hx)
      · exact ⟨⟨hx.1, by linarith [hx.2]⟩, L - 1, ⟨by linarith, le_rfl⟩,
          Or.inr (by linarith [hx.2])⟩
      · exact ⟨⟨by linarith [hx.1], hx.2⟩, 0, ⟨le_rfl, by linarith⟩,
          Or.inl (by linarith [hx.1])⟩
  have hd : Disjoint (Set.Ico (0 : ℝ) (L - 2)) (Set.Ioc 1 (L - 1)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (show ¬ x < L - 2 by linarith [hy.1]) hx.2
  refine ⟨h, ?_⟩
  rw [h, MeasureTheory.measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2 - 0),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 1 - 1)]
  congr 1
  ring
