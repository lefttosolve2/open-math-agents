import OMAStatements.S_mo_301315

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  refine ⟨?_, by decide⟩
  have h9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
  have hp : (9 : ℕ).primeFactors = {3} := by
    rw [show (9:ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  simp only [OMA.S_mo_301315.psi, h9, hp]
  norm_num [Finset.sum_insert, jacobiSym.one_right]
