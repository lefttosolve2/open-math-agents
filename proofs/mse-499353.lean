import OMAStatements.S_mse_499353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_499353.main := by
  intro A B C hA hA' hB hB' hC hC' hs
  have hpi := Real.pi_pos
  have kA := Real.mul_le_sin hA.le hA'
  have kB := Real.mul_le_sin hB.le hB'
  have kC := Real.mul_le_sin hC.le hC'
  have hsum : 2 / Real.pi * A + 2 / Real.pi * B + 2 / Real.pi * C = 2 := by
    rw [show 2 / Real.pi * A + 2 / Real.pi * B + 2 / Real.pi * C = 2 / Real.pi * (A + B + C) by ring, hs]
    exact div_mul_cancel₀ 2 Real.pi_ne_zero
  have hlt : A < Real.pi / 2 ∨ B < Real.pi / 2 ∨ C < Real.pi / 2 := by
    by_contra h
    push_neg at h
    linarith [h.1, h.2.1, h.2.2]
  rcases hlt with h | h | h
  · linarith [Real.mul_lt_sin hA h]
  · linarith [Real.mul_lt_sin hB h]
  · linarith [Real.mul_lt_sin hC h]
