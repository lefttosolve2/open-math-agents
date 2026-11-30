import OMAStatements.S_mo_186534

open OMA.S_mo_186534 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  have he : eligible L = Ico 0 (L-2) ∪ Ioc 1 (L-1) := by
    ext x
    change ((0 ≤ x ∧ x ≤ L-1) ∧
      ∃ y, (0 ≤ y ∧ y ≤ L-1) ∧ (y+1<x ∨ x+1<y)) ↔
      (0 ≤ x ∧ x < L-2) ∨ (1 < x ∧ x ≤ L-1)
    constructor
    · rintro ⟨⟨hlo,hhi⟩,y,⟨hy0,hy1⟩,h | h⟩
      · exact Or.inr ⟨by linarith,hhi⟩
      · exact Or.inl ⟨hlo,by linarith⟩
    · rintro (⟨hx0,hx1⟩ | ⟨hx0,hx1⟩)
      · exact ⟨⟨hx0,by linarith⟩,L-1,⟨by linarith,le_rfl⟩,Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith,hx1⟩,0,⟨le_rfl,by linarith⟩,Or.inl (by linarith)⟩
  refine ⟨he,?_⟩
  have hdis : Disjoint (Ico (0:ℝ) (L-2)) (Ioc 1 (L-1)) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    linarith only [hx.2,hy.1,h₃]
  rw [he, measure_union hdis measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
  congr 1
  ring