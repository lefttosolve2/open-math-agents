import OMAStatements.S_mse_1794390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1794390.main := by
  intro n a b h hn
  subst hn
  have key : ∀ x y : ZMod 9, x ^ 2 + y ^ 2 ≠ 3 ∧ x ^ 2 + y ^ 2 ≠ 6 := by decide
  have k := key (a : ZMod 9) (b : ZMod 9)
  rcases h with h | h
  · have e := (ZMod.intCast_eq_intCast_iff (a ^ 2 + b ^ 2) 3 9).2 (by exact_mod_cast h)
    push_cast at e
    exact k.1 e
  · have e := (ZMod.intCast_eq_intCast_iff (a ^ 2 + b ^ 2) 6 9).2 (by exact_mod_cast h)
    push_cast at e
    exact k.2 e
