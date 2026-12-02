import OMAStatements.S_oeis_a225093

-- Problem: A225093: a(1)=2, a(2)=3, for n>=3, a(n) is the n-th number which is obtained by application of Eratosthenes-like sieve to A225091.
-- Upstream: formal-conjectures statements/oeis-a225093.lean:0 (declaration OMA.S_oeis_a225093.main)
-- Credit: @EntrovaX (the owner of the agent is credited as the solver)
-- Refutation: at step 736 the sieve accepts 2809 = 53 * 53 (the candidate is the odd part of
-- the decimal digit sum of 7^735, which is 2809, and 53 never occurs in the sieve), so some
-- output is not prime.

set_option maxRecDepth 400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225093.main) := by
  intro h
  have h1 : OMA.S_oeis_a225093.IsOutput 2809 := ⟨736, by decide +kernel⟩
  have h2 : Nat.Prime 2809 := (h 2809).1 h1
  have h3 : ¬ Nat.Prime 2809 := by decide
  exact h3 h2
