import OMAStatements.S_mo_186534

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  have hset : OMA.S_mo_186534.eligible L = Ico 0 (L-2) ∪ Ioc 1 (L-1) := by
    ext x
    simp only [OMA.S_mo_186534.eligible, mem_setOf_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxL⟩, y, ⟨hy0, hyL⟩, hlt⟩
      rcases hlt with h1 | h2
      · right; exact ⟨by linarith, hxL⟩
      · left; exact ⟨hx0, by linarith⟩
    · rintro (⟨hx0, hxL2⟩ | ⟨h1x, hxL⟩)
      · refine ⟨⟨hx0, by linarith⟩, L-1, ⟨by linarith, le_refl _⟩, Or.inr ?_⟩
        linarith
      · refine ⟨⟨by linarith, hxL⟩, 0, ⟨le_refl _, by linarith⟩, Or.inl ?_⟩
        linarith
  refine ⟨hset, ?_⟩
  have hdisj : Disjoint (Ico 0 (L-2)) (Ioc 1 (L-1)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [mem_Ico] at hx
    simp only [mem_Ioc] at hy
    linarith [hx.2, hy.1]
  have hvol : volume (Ico 0 (L-2) ∪ Ioc 1 (L-1)) = ENNReal.ofReal (2*(L-2)) := by
    rw [measure_union hdisj measurableSet_Ioc]
    rw [Real.volume_Ico, Real.volume_Ioc]
    simp only [sub_zero]
    have hL : L - 1 - 1 = L - 2 := by ring
    rw [hL]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  rw [hset, hvol]
  have htarget : (ENNReal.ofReal (2*(L-2))).toReal = 2*(L-2) :=
    ENNReal.toReal_ofReal (by linarith)
  rw [htarget]
