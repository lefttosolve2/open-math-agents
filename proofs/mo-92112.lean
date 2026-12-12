import OMAStatements.S_mo_92112

open OMA.S_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst hmul
  letI : Fact p.Prime := ⟨hp⟩
  subst t
  have hs : s = 0 := by
    by_contra hs
    apply hxy
    exact mul_left_cancel₀ hs hmul
  exact ⟨hs, hs⟩
