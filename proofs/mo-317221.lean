import OMAStatements.S_mo_317221

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  have hn_ne : n ≠ 0 := by
    intro h
    subst h
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hm : s m ≤ L := hprev m (Nat.lt_succ_self m)
  have hs : s (m + 1) ≤ s m + 1 := hstep m
  have hlt : L < s (m + 1) := hcross
  show s (m + 1) = L + 1
  omega
