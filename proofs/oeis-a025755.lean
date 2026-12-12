import OMAStatements.S_oeis_a025755

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a025755.lean (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a025755.main := by
  rintro (_|_|k) h <;> try omega
  simp [OMA.S_oeis_a025755.a, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
  field_simp
  ring
