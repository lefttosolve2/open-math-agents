import OMAStatements.S_mo_77434
import Mathlib

open OMA.S_mo_77434 in
-- The cross block is rotated on both sides, so its squared norm is (c^2+s^2)(u^2+v^2)(x^2+y^2+z^2+w^2).
theorem OMA.solution : type_of% @OMA.S_mo_77434.main := by
  intro a d b e f g x y z w c s u v hleft hright h₁ h₂
  have hc : crossBlock x y z w c s u v
      = (c ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
    unfold crossBlock; ring
  show 2 * ((residual a d b c s) ^ 2 + (residual e f g u v) ^ 2 + crossBlock x y z w c s u v)
    = 2 * (b ^ 2 + g ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) - 2 * (b ^ 2 + g ^ 2)
  rw [h₁, h₂, hc, hleft, hright]
  ring
