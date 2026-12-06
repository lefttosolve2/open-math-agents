import OMAStatements.S_mo_392844

open OMA.S_mo_392844 in
theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ topPD
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    refine ⟨⟨LinearMap.toSpanSingleton R X x, ?_⟩, ?_⟩
    · exact continuous_id.smul continuous_const
    · intro m
      show q (m • x) = f m
      rw [map_smul, hx, ← map_smul, smul_eq_mul, mul_one]
  · intro h
    have hs := h d (Nat.pos_iff_ne_zero.mp hd)
    have h01 : topPD.symm 0 = topPD.symm 1 := Subsingleton.elim _ _
    exact zero_ne_one (topPD.symm.injective h01)
