import OMAStatements.S_mo_120545
import Mathlib.Tactic

/-!
# Proof for MO 120545 (Clearing denominators in a two-term reciprocal sum)

Away from `a + b * x = 0` and `c + d * x = 0`, combining fractions via `div_add_div` turns
`u / (a + b * x) + v / (c + d * x) = 0` into `(u * (c + d * x) + (a + b * x) * v) / ((a + b * x) * (c + d * x)) = 0`,
which holds iff `u * (c + d * x) + v * (a + b * x) = 0`.
-/

/-- Proves `OMA.S_mo_120545.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  rw [div_add_div _ _ h1 h2, div_eq_zero_iff]
  simp [h1, h2, mul_comm]
