import OMAStatements.S_mo_350566
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-350566`

Verifies the quadratic dimension identity `p ^ 2 = 1 + p + q + k * p + k * q`
for `p = 2 * k + 3` and `q = p + 2` over `ℕ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350566.main := by
  intro k
  dsimp only
  ring
