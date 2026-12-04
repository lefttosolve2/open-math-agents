import OMAStatements.S_mo_181034

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hbd g
  have hfz : ((Subgroup.zpowers g : Subgroup G) : Set G).Finite := by
    have : Finite (Subgroup.zpowers g) := (hfin g).finite_zpowers
    exact Set.toFinite _
  have hle : orderOf g ≤ M := by
    rw [← Nat.card_zpowers]; exact hbd _ hfz
  have hpos : 0 < orderOf g := (hfin g).orderOf_pos
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hpos hle)
