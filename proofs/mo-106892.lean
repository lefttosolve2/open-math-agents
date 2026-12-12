import OMAStatements.S_mo_106892
import Mathlib.Tactic

/-!
# Proof for MO 106892 (Interval precedence as four endpoint inequalities)

Since `a ≤ b` and `c ≤ d`, `b < c` already implies `a < c`, `a < d`, and `b < d` by transitivity;
the reverse implication reads off the third conjunct `b < c`.
-/

/-- Proves `OMA.S_mo_106892.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor <;> intro h
  · refine ⟨?_, ?_, h, ?_⟩ <;> linarith
  · exact h.2.2.1
