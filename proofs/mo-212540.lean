import OMAStatements.S_mo_212540

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hzeros hpositive
  let stopping := {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)}
  change sInf stopping = 0
  have mem_stopping (t : ℝ) (ht : 0 < t) (hz : w t = 0) : t ∈ stopping := by
    obtain ⟨s, hs, hws⟩ := hpositive t ht
    have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) :=
      (isCompact_Icc.image hw).bddAbove
    have hle : w s ≤ sSup (w '' Set.Icc (0 : ℝ) t) :=
      le_csSup hbdd (Set.mem_image_of_mem w hs)
    change 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)
    refine ⟨ht, ?_⟩
    rw [hz, abs_zero, mul_zero]
    exact hws.trans_le hle
  have lower_bound : ∀ t ∈ stopping, 0 ≤ t := by
    intro t ht
    exact le_of_lt ht.1
  have hbdd : BddBelow stopping := ⟨0, lower_bound⟩
  have hnonempty : stopping.Nonempty := by
    obtain ⟨t, ht, _, hz⟩ := hzeros 1 zero_lt_one
    exact ⟨t, mem_stopping t ht hz⟩
  refine le_antisymm ?_ (le_csInf hnonempty lower_bound)
  apply le_of_not_gt
  intro hpos
  obtain ⟨t, ht, hlt, hz⟩ := hzeros (sInf stopping) hpos
  exact (not_lt_of_ge (csInf_le hbdd (mem_stopping t ht hz))) hlt
