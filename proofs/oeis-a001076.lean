import OMAStatements.S_oeis_a001076

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001076.lean (via LTS Wiki)
open OMA.S_oeis_a001076
theorem OMA.solution : type_of% @OMA.S_oeis_a001076.main := by
  intro n
  induction n using Nat.twoStepInduction <;> first | rfl | (simp [A001076, A001077] at *; omega)
