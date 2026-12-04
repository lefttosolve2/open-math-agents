import OMAStatements.S_mo_193957

namespace OMA.P_mo_193957

open OMA.S_mo_193957

theorem solution : ∀ g : Equiv.Perm (Fin 3), g * g = 1 →
    Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) ≠ ⊤ := by
  intro g hg htop
  have hsub : (Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ⊆
      {1, g} := by
    let H : Subgroup (Equiv.Perm (Fin 3)) :=
      { carrier := {1, g}
        mul_mem' := by
          intro a b ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hg]
        one_mem' := Or.inl rfl
        inv_mem' := by
          intro a ha
          rcases ha with ha | ha
          · rw [ha]; exact Or.inl inv_one
          · rw [ha]; exact Or.inr (inv_eq_of_mul_eq_one_right hg) }
    have hle : Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) ≤ H :=
      (Subgroup.closure_le H).mpr (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact Or.inr rfl)
    exact hle
  have h3 : ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ x = g := by
    intro x
    have hx : x ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by rw [htop]; trivial
    exact hsub hx
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) ≤ 2 := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) ⊆ {1, g} := by
      intro x _
      simpa using h3 x
    calc
      Fintype.card (Equiv.Perm (Fin 3)) = (Finset.univ : Finset (Equiv.Perm (Fin 3))).card := rfl
      _ ≤ ({1, g} : Finset (Equiv.Perm (Fin 3))).card := Finset.card_le_card huniv
      _ ≤ 2 := Finset.card_le_two
  have h6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  omega

end OMA.P_mo_193957

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := OMA.P_mo_193957.solution
