import OMAStatements.S_mo_193957

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g hg h
  have hz : Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) = Subgroup.zpowers g :=
    Subgroup.zpowers_eq_closure g |>.symm
  rw [hz] at h
  have hc : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
  rw [h, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  have h2 : g ^ 2 = 1 := by rw [sq]; exact hg
  have := orderOf_dvd_of_pow_eq_one h2
  rw [← hc] at this
  norm_num [Nat.factorial] at this
