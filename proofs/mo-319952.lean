import OMAStatements.S_mo_319952

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 319952

Nakayama's lemma states that if `N` is a finitely generated submodule of a module over a commutative
ring `R`, `I` is an ideal contained in the Jacobson radical `Ideal.jacobson ⊥`, and `N ≤ I • N`,
then `N = ⊥`. In Mathlib this is `Submodule.eq_bot_of_le_smul_of_le_jacobson_bot`.
-/

/-- Nakayama's lemma for finitely generated submodules over a commutative ring. -/
theorem OMA.solution : type_of% @OMA.S_mo_319952.main := by
  intro _ _ _ _ _ I N hN hIN hI
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I N hN hIN hI
