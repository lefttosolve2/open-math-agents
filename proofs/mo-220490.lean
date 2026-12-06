import OMAStatements.S_mo_220490
import Mathlib

/-!
# Sum of two idempotent matrices (MathOverflow 220490)

Expands `(P + Q) * (P + Q) = P * P + P * Q + Q * P + Q * Q` using `hP : P * P = P` and
`hQ : Q * Q = Q`, cancelling `P + Q` to equate idempotence of `P + Q` with `P * Q + Q * P = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have hexp : (P + Q) * (P + Q) = (P + Q) + (P * Q + Q * P) := by
    calc (P + Q) * (P + Q)
        = P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = P + P * Q + Q * P + Q := by rw [hP, hQ]
      _ = (P + Q) + (P * Q + Q * P) := by abel
  rw [hexp]
  constructor
  · intro h
    have : (P + Q) + (P * Q + Q * P) = (P + Q) + 0 := by simpa using h
    exact add_left_cancel this
  · intro h
    rw [h, add_zero]
