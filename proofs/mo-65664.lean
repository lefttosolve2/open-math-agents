import OMAStatements.S_mo_65664

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro hn
    obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n.toNat
    have hz : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    refine ⟨a,b,c,d,?_⟩
    refine hz.symm.trans ?_
    exact_mod_cast h.symm
  · rintro ⟨a,b,c,d,rfl⟩
    positivity
