import OMAStatements.S_mo_308678
import Mathlib

-- Credit: @Oceanswave

/-!
Sylow's third theorem for arbitrary groups with finitely many Sylow `p`-subgroups:
`Nat.card (Sylow p G) ≡ 1 [MOD p]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_308678.main :=
  fun G _ p _ _ => card_sylow_modEq_one p G
