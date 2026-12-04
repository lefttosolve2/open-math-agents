import OMAStatements.S_mse_754336
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_754336.main := by
  intro x a b hx _ _ hab
  subst hab
  rw [← ZMod.natCast_eq_zero_iff] at hx ⊢
  push_cast at hx ⊢
  generalize (a : ZMod 24) = u at hx ⊢
  generalize (b : ZMod 24) = v at hx ⊢
  revert u v
  decide
