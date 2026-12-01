import OMAStatements.S_mo_409634

open Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_409634.main := by
  classical
  intro k _ n m d L _
  apply le_antisymm
  · apply le_iInf
    intro c
    apply Ideal.radical_mono
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (L i) (Finset.mem_univ (c i)))
      (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hP
    letI : P.IsPrime := hP.2
    have hex : ∀ i, ∃ j, L i j ∈ P := by
      intro i
      have hp : (∏ j : Fin (d i), L i j) ∈ P :=
        hP.1 (Ideal.subset_span ⟨i, rfl⟩)
      obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
      exact ⟨j, hj⟩
    choose c hc using hex
    apply le_trans (iInf_le _ c)
    apply hP.2.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hc i
