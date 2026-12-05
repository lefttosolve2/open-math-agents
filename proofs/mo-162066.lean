import OMAStatements.S_mo_162066
import Mathlib

/-!
Substitute P = A*B and Q = B*A; the trace is invariant under swapping the factors of a product,
also for rectangular matrices (`Matrix.trace_mul_comm`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_162066.main := by
  rintro p q P Q ⟨A, B, rfl, rfl⟩
  exact Matrix.trace_mul_comm A B
