import OMAStatements.S_mo_162066
import Mathlib.Tactic

/-!
# Proof for MO 162066 (Trace equality for P = AB and Q = BA)

Directly by cyclicity of matrix trace `Matrix.trace_mul_comm`.
-/

/-- Proves `OMA.S_mo_162066.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_162066.main := by
  rintro p q P Q ⟨A, B, rfl, rfl⟩
  exact Matrix.trace_mul_comm A B
