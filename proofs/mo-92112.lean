import OMAStatements.S_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst hmul
  haveI : Fact p.Prime := ⟨hp⟩
  subst hst
  have hsub : s * (x - y) = 0 := by linear_combination hmul
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rcases mul_eq_zero.mp hsub with hs | h0
  · exact ⟨hs, hs⟩
  · exact absurd h0 hne
