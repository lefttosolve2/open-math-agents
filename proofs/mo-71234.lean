import OMAStatements.S_mo_71234
import Mathlib.Tactic

/-!
# Proof for MO 71234 (A finite binomial sum)

Expanding the four-term sum over `Finset.range 4` reduces the identity to a polynomial identity
in `a` and `x`, closed by `ring`.
-/

/-- Proves `OMA.S_mo_71234.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_71234.main := by
  intro a x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring
