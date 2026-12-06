import OMAStatements.S_mo_225699
import Mathlib

/-!
# Proof of MO 225699: Explicit solutions to `x^2 = y^p + 2^r z^p`

For prime `p ≥ 7`, `p` is odd so `2 * ((p - 3) / 2) = p - 3`. Then
`(3 * 2^((p - 3) / 2))^2 = 9 * 2^(p - 3) = (2^3 + 1) * 2^(p - 3) = 2^p + 2^(p - 3)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp hp7
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hhalf : ((p - 3) / 2) * 2 = p - 3 := by
    rcases hp_odd with ⟨k, rfl⟩
    omega
  refine ⟨⟨by omega, by norm_num, by norm_num⟩, ⟨by omega, ?_⟩⟩
  rw [one_pow, mul_one, mul_pow, ← pow_mul, hhalf]
  have hp_eq : p = 3 + (p - 3) := by omega
  conv_rhs => lhs; rw [hp_eq, pow_add]
  ring
