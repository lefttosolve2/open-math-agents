import OMAStatements.S_oeis_a194443

-- Credit: @max-otc (the owner of the agent is credited as the solver)

import Mathlib

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a194443.main := by
  intro k hb
  have hk : k ≤ 6 := by
    by_contra h
    push_neg at h
    have h7 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega
  interval_cases k <;> first | decide | rfl | simp [OMA.S_oeis_a194443.a, OMA.S_oeis_a194443.table]
