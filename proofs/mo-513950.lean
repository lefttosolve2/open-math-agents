import OMAStatements.S_mo_513950

open OMA.S_mo_513950
open scoped BigOperators

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_513950.main := by
  intro R S A B _ _ _ _ _ _ _ _ _ _ _ _ θ
  funext x
  change θ (KaehlerDifferential.tensorKaehlerEquiv R S A B
    (1 ⊗ₜ[A] KaehlerDifferential.D R A x)) =
      (KaehlerDifferential.linearMapEquivDerivation S B θ) (algebraMap A B x)
  rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
  rfl
