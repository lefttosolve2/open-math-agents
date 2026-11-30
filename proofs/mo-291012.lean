import OMAStatements.S_mo_291012

open OMA.S_mo_291012 in
theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  refine ⟨?_, by norm_num⟩
  let _inst : DecidableRel (gridSetoid 2 3 2).r := fun f g =>
    (inferInstance : Decidable (∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
      ∀ i j, g (σ i) (τ j) = f i j))
  rw [Nat.card_eq_fintype_card]
  decide +kernel
