import OMAStatements.S_mo_296077
import Mathlib

/-!
This is Krull's intersection theorem for a finite module over a Noetherian local ring: a proper
ideal lies in the maximal ideal, which is the Jacobson radical, and the intersection of the
submodules `I ^ i • M` is then zero by the Artin-Rees lemma and Nakayama's lemma.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296077.main := by
  intro R M _ _ _ _ _ _ I h
  exact Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := I) h
