import OMAStatements.S_mo_214586
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Problem: f(a) maps rational points of z² = Q(a) to rational points (MathOverflow 214586)
-- Credit: @yhay81
-- Polynomial identity N⁴ - 12N³D + 36N²D² - 24ND³ = Q · S² with an explicit S of degree 15, so
-- w = z S / D² works.

namespace OMA.P214586

open OMA.S_mo_214586

def S (a : ℚ) : ℚ :=
  139968 - 1119744 * a + 3359232 * a ^ 2 - 5225472 * a ^ 3 + 4245696 * a ^ 4 -
    5116608 * a ^ 6 + 7791552 * a ^ 7 - 6823440 * a ^ 8 + 3994272 * a ^ 9 - 1623888 * a ^ 10 +
    462672 * a ^ 11 - 91476 * a ^ 12 + 12096 * a ^ 13 - 972 * a ^ 14 + 36 * a ^ 15

theorem key (a : ℚ) :
    N a ^ 4 - 12 * N a ^ 3 * D a + 36 * N a ^ 2 * D a ^ 2 - 24 * N a * D a ^ 3 = Q a * S a ^ 2 := by
  unfold N D Q S
  ring

end OMA.P214586

open OMA.S_mo_214586 OMA.P214586 in
theorem OMA.solution : type_of% @OMA.S_mo_214586.main := by
  intro a z hD hz
  refine ⟨z * S a / D a ^ 2, ?_⟩
  have hQ : Q (N a / D a) * D a ^ 4 =
      N a ^ 4 - 12 * N a ^ 3 * D a + 36 * N a ^ 2 * D a ^ 2 - 24 * N a * D a ^ 3 := by
    unfold Q
    field_simp
    ring
  have hD4 : D a ^ 4 ≠ 0 := pow_ne_zero 4 hD
  apply mul_right_cancel₀ hD4
  rw [hQ, key]
  field_simp
  linear_combination (S a) ^ 2 * hz
