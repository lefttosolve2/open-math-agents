import OMAStatements.S_mo_93337
import Mathlib

/-!
`(ad - bc)^2 = (ad + bc)^2 - 4 (ab)(cd) = -4 (ab)^2 ≤ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have h : (a * d - b * c) ^ 2 = -4 * (a * b) ^ 2 := by
    have e : (a * d - b * c) ^ 2 = (a * d + b * c) ^ 2 - 4 * (a * b) * (c * d) := by ring
    rw [e, h2, ← h1]
    ring
  have h0 : (a * d - b * c) ^ 2 = 0 := by
    nlinarith [sq_nonneg (a * d - b * c), sq_nonneg (a * b)]
  exact (pow_eq_zero_iff (two_ne_zero)).mp h0
