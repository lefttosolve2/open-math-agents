import OMAStatements.S_mo_291012

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- The relation is decidable (finitely many row and column permutations), so the quotient is a
-- finite type whose cardinality is computed by evaluation; the Burnside sum is arithmetic.

open OMA.S_mo_291012 in
theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  refine ⟨?_, by norm_num⟩
  let inst : DecidableRel (fun f g : Fin 2 → Fin 3 → Fin 2 => (gridSetoid 2 3 2).r f g) :=
    fun f g => show Decidable (∃ (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3)),
      ∀ i j, g (σ i) (τ j) = f i j) from inferInstance
  let instQ : Fintype (Quotient (gridSetoid 2 3 2)) := @Quotient.fintype _ _ _ inst
  rw [Nat.card_eq_fintype_card]
  set_option maxRecDepth 200000 in decide
