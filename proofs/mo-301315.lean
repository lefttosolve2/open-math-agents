import OMAStatements.S_mo_301315

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  refine ⟨?_, by decide⟩
  have h1 : jacobiSym 2 1 = 1 := jacobiSym.one_right 2
  have h3 : jacobiSym 2 3 = -1 := by
    rw [jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have h9 : jacobiSym 2 9 = 1 := by
    rw [jacobiSym.at_two (by decide : Odd 9), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have hd : Nat.divisors 9 = {1, 3, 9} := by decide
  have hp : Nat.primeFactors 9 = {3} := by
    have h : (9:ℕ) = 3 ^ 2 := rfl
    rw [h, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_three]
  simp [OMA.S_mo_301315.psi, hd, hp, h1, h3, h9]
