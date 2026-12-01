import OMAStatements.S_mo_259824

/-!
The statement is false for `n = 2`: the full symmetric group on two points is transitive, has
order `2` (so it is a `2`-group, hence nilpotent), and its nontrivial element is a transposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259824.main) := by
  intro H
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 2))) = 2 ^ 1 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hnil : Group.IsNilpotent (⊤ : Subgroup (Equiv.Perm (Fin 2))) :=
    (IsPGroup.of_card hcard).isNilpotent
  exact H 2 ⊤ (fun a b => ⟨Equiv.swap a b, Subgroup.mem_top _, Equiv.swap_apply_left a b⟩) hnil
    (Equiv.swap 0 1) (Subgroup.mem_top _) ⟨0, 1, by decide, rfl⟩
