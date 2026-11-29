import OMAStatements.S_oeis_a253628

open OMA.S_oeis_a253628

theorem OMA.solution : type_of% @OMA.S_oeis_a253628.main := by
  intro p hp
  have hsmall : 1 < p := hp.one_lt
  simp [a, psi, hp.primeFactors, hp.factorization, Nat.add_mod, Nat.mod_eq_of_lt hsmall]