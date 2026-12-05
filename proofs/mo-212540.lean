import OMAStatements.S_mo_212540

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hpos
  let S : Set ℝ := {t | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc 0 t)}
  have hnear (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ S, t < ε := by
    obtain ⟨t, ht, hte, hwt⟩ := hz ε hε
    obtain ⟨s, hs, hws⟩ := hpos t ht
    refine ⟨t, ⟨ht, ?_⟩, hte⟩
    rw [hwt, abs_zero, mul_zero]
    exact hws.trans_le (le_csSup ((isCompact_Icc.image hw).bddAbove) ⟨s, hs, rfl⟩)
  have hnonempty : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := hnear 1 zero_lt_one
    exact ⟨t, ht⟩
  have hbound : 0 ∈ lowerBounds S := fun _ ht => ht.1.le
  change sInf S = 0
  refine le_antisymm (le_of_not_gt ?_) (le_csInf hnonempty hbound)
  intro hp
  obtain ⟨t, ht, hlt⟩ := hnear (sInf S) hp
  exact (not_lt_of_ge (csInf_le ⟨0, hbound⟩ ht)) hlt
