import OMAStatements.S_mo_513950
import Mathlib

/-!
Evaluate both sides at `x`. The base-change isomorphism sends `1 ⊗ D x` to
`1 • D (algebraMap A B x)`, and the derivation attached to `θ` is `b ↦ θ (D b)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_513950.main := by
  intro R S A B _ _ _ _ _ _ _ _ _ _ _ _ θ
  funext x
  show θ (KaehlerDifferential.tensorKaehlerEquiv R S A B
      (TensorProduct.tmul A (1 : B) (KaehlerDifferential.D R A x))) =
    KaehlerDifferential.linearMapEquivDerivation S B θ (algebraMap A B x)
  rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul,
    KaehlerDifferential.linearMapEquivDerivation_apply_apply]
