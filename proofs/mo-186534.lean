import OMAStatements.S_mo_186534

open OMA.S_mo_186534 Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  have E : eligible L = Ico 0 (L-2) ∪ Ioc 1 (L-1) := by
    ext x
    simp only [eligible, mem_setOf_eq, mem_union, mem_Icc, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨a,b⟩,y,⟨c,d⟩, h|h⟩
      · exact Or.inr ⟨by linarith, b⟩
      · exact Or.inl ⟨a, by linarith⟩
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨⟨a,by linarith⟩,L-1,⟨by linarith,le_rfl⟩,Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith,b⟩,0,⟨le_rfl,by linarith⟩,Or.inl (by linarith)⟩
  refine ⟨E,?_⟩
  have D : Disjoint (Ico 0 (L-2)) (Ioc 1 (L-1)) :=
    disjoint_left.mpr fun x hx hy => by linarith [hx.2,hy.1]
  rw [E, measure_union D measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring
