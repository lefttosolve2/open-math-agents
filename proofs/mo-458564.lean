import OMAStatements.S_mo_458564

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  obtain ⟨J, hIJ⟩ := ComplementedLattice.exists_isCompl I
  have htop : (1 : R) ∈ I ⊔ J := by
    rw [hIJ.codisjoint.eq_top]
    exact Submodule.mem_top
  obtain ⟨e, heI, f, hfJ, hef⟩ := Submodule.mem_sup.mp htop
  have hmul : ∀ x ∈ I, x * e = x := by
    intro x hxI
    have hxfI : x - x * e ∈ I := sub_mem hxI (I.smul_mem x heI)
    have hxfeq : x - x * e = x * f := by
      calc
        x - x * e = x * 1 - x * e := by rw [mul_one]
        _ = x * (e + f) - x * e := by rw [hef]
        _ = (x * e + x * f) - x * e := by rw [mul_add]
        _ = x * f := by rw [add_sub_cancel_left]
    have hxfJ : x * f ∈ J := J.smul_mem x hfJ
    have hbot : x * f ∈ I ⊓ J := ⟨hxfeq ▸ hxfI, hxfJ⟩
    rw [hIJ.disjoint.eq_bot, Submodule.mem_bot] at hbot
    rw [hbot] at hxfeq
    exact (sub_eq_zero.mp hxfeq).symm
  refine ⟨e, hmul e heI, le_antisymm ?_ ?_⟩
  · intro x hxI
    rw [← hmul x hxI]
    exact Submodule.smul_mem _ x (Submodule.subset_span rfl)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heI)
