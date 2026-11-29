import OMAStatements.S_mo_247291
-- Problem mo-247291: the statement claims that if U is unitary and conj(U) * U = D is diagonal with unit-modulus
-- entries, then D^2 = 1.
-- Upstream: statements/mo-247291.lean (declaration OMA.S_mo_247291.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Refutation: take n = 2 and U = [[0, 1], [i, 0]]. U is unitary, conj(U) * U = diag(i, -i), whose entries have
-- modulus 1, but diag(i, -i)^2 = -1 is not the identity.

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247291.main) := by
  intro h
  have := congrFun (congrFun (h 2 !![0, 1; Complex.I, 0] (by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, star_apply])
    ![Complex.I, -Complex.I] (by simp [Fin.forall_fin_succ]) (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, diagonal])) 0) 0
  norm_num [pow_two, mul_apply, diagonal, Complex.ext_iff] at this
