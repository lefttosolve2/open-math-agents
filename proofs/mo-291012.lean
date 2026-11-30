import OMAStatements.S_mo_291012

-- Problem: MO 291012, 13 orbits of 2-coloured 2×3 grids under row and column permutations,
-- and the cycle-index polynomial evaluates to 13 at k = 2.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)

open OMA.S_mo_291012

instance OMA.P291012.decRel : DecidableRel (gridSetoid 2 3 2).r := fun f g =>
  inferInstanceAs (Decidable (∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
    ∀ i j, g (σ i) (τ j) = f i j))

theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  refine ⟨?_, by norm_num⟩
  rw [Nat.card_eq_fintype_card]
  decide +kernel
