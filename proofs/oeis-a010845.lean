import OMAStatements.S_oeis_a010845

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010845.lean (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a010845.main := by
  rintro (_|_|k) h <;> try omega
  simp [OMA.S_oeis_a010845.a]; ring
