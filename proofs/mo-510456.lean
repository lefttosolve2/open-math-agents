import OMAStatements.S_mo_510456
import Mathlib

/-!
# Proof of MO 510456: Worked example a_{10, 2} = 45

Certifies all eight first-appearance claims `FirstAt 10 2 d k` and coverage for all digits
`d < 10` within `1 ≤ k ≤ 45` by pure kernel `decide +kernel`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_510456.main := by
  decide +kernel
