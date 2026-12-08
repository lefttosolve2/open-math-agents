import OMAStatements.S_mo_186534

open OMA.S_mo_186534
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  have hset : eligible L = Ico 0 (L - 2) ∪ Ioc 1 (L - 1) := by
    ext x
    constructor
    · intro hx
      simp only [eligible, mem_setOf_eq, mem_Icc] at hx
      rcases hx with ⟨⟨hx0, hxL⟩, y, ⟨hy0, hyL⟩, hxy⟩
      simp only [mem_union, mem_Ico, mem_Ioc]
      rcases hxy with hxy | hxy
      · exact Or.inr ⟨by linarith, hxL⟩
      · exact Or.inl ⟨hx0, by linarith⟩
    · intro hx
      simp only [mem_union, mem_Ico, mem_Ioc] at hx
      simp only [eligible, mem_setOf_eq, mem_Icc]
      rcases hx with hx | hx
      · rcases hx with ⟨hx0, hxL2⟩
        refine ⟨⟨hx0, by linarith⟩, L - 1, ⟨by linarith, le_rfl⟩, Or.inr ?_⟩
        linarith
      · rcases hx with ⟨hx1, hxL⟩
        refine ⟨⟨by linarith, hxL⟩, 0, ⟨le_rfl, by linarith⟩, Or.inl ?_⟩
        linarith
  refine ⟨hset, ?_⟩
  have hdisj : Disjoint (Ico 0 (L - 2)) (Ioc 1 (L - 1)) := by
    rw [Set.disjoint_left]
    intro x hxleft hxright
    simp only [mem_Ico] at hxleft
    simp only [mem_Ioc] at hxright
    linarith
  rw [hset, measure_union hdisj measurableSet_Ioc]
  rw [Real.volume_Ico, Real.volume_Ioc]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 2 - 0),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L - 1 - 1)]
  ring
