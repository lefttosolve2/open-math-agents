import OMAStatements.S_mo_139299
import Mathlib

/-!
# Proof of MO 139299: Equal-coordinate maximum of x² + x y + y² on the unit circle

Taking `t = 1 / √2` gives `t ^ 2 + t ^ 2 = 1` and `t ^ 2 + t * t + t ^ 2 = 3 / 2`.
For any `(x, y)` on `x ^ 2 + y ^ 2 = 1`, the identity
`x ^ 2 + x * y + y ^ 2 = 3 / 2 - (x - y) ^ 2 / 2` yields `x ^ 2 + x * y + y ^ 2 ≤ 3 / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  let t : ℝ := 1 / Real.sqrt 2
  have ht2 : t ^ 2 = 1 / 2 := by
    dsimp [t]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨t, by linarith, ?_⟩
  intro x y hxy
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  nlinarith
