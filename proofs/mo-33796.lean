import OMAStatements.S_mo_33796

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_33796

private lemma main_aux : ∀ (n : ℕ) (p : Fin n → ℕ) (D : ℕ),
    Nat.card {π : Equiv.Perm (Fin n) // feasible p D π} =
      if (∑ i, p i) ≤ D then n.factorial else 0 := by
  intro n p D
  split_ifs with hD
  · have hall : ∀ π : Equiv.Perm (Fin n), feasible p D π := by
      intro π k
      calc ∑ i ∈ Finset.Iic k, p (π i)
          ≤ ∑ i : Fin n, p (π i) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ∑ i : Fin n, p i := Equiv.sum_comp π p
        _ ≤ D := hD
    have heq : {π : Equiv.Perm (Fin n) // feasible p D π} ≃ Equiv.Perm (Fin n) :=
      { toFun := Subtype.val
        invFun := fun π => ⟨π, hall π⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  · have hnone : IsEmpty {π : Equiv.Perm (Fin n) // feasible p D π} := by
      refine ⟨fun ⟨π, hπ⟩ => hD ?_⟩
      cases n with
      | zero => simp
      | succ m =>
        have hk := hπ ⟨m, Nat.lt_succ_self m⟩
        have huniv : Finset.Iic (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Finset.univ := by
          ext i
          simp [Fin.le_def]
          omega
        rw [huniv, Equiv.sum_comp π p] at hk
        exact hk
    have : IsEmpty {π : Equiv.Perm (Fin n) // feasible p D π} := hnone
    letI : Fintype {π : Equiv.Perm (Fin n) // feasible p D π} := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]

end OMA.S_mo_33796

theorem OMA.solution : type_of% @OMA.S_mo_33796.main := OMA.S_mo_33796.main_aux
