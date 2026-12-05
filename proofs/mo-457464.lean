import OMAStatements.S_mo_457464
import Mathlib

/-!
x * (y + B * z) = x * y + B * (x * z) with x * y < B, so the remainder mod B is x * y
and the quotient is x * z.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := by
  intro x y z B hB hxy
  have e : x * (y + B * z) = x * y + B * (x * z) := by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy, Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt hxy, zero_add]
  exact ⟨rfl, rfl⟩
