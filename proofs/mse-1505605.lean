import OMAStatements.S_mse_1505605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1505605.main := by
  intro p _ a b
  first
    | exact add_pow_char (R := ZMod p) (p := p) (x := a) (y := b)
    | exact add_pow_char (ZMod p) p a b
    | exact add_pow_char p a b
    | exact add_pow_char _ a b
    | exact add_pow_char
