import OMAStatements.S_mo_334778

open Matrix Polynomial OMA.S_mo_334778

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  let A := phaseMatrix N M β θ
  let P := (X : Polynomial ℂ)^k %ₘ A.charpoly
  change (A^k).trace = ∑ j ∈ Finset.range N, P.coeff j * (A^j).trace
  by_cases hN : N = 0
  · subst N
    simp [Matrix.trace]
  have hne : A.charpoly ≠ 1 := by
    intro he
    have h := Matrix.charpoly_natDegree_eq_dim A
    rw [he, natDegree_one, Fintype.card_fin] at h
    exact hN h.symm
  have hp : P.natDegree < N := by
    have h := natDegree_modByMonic_lt ((X : Polynomial ℂ)^k) A.charpoly_monic hne
    simpa only [A.charpoly_natDegree_eq_dim, Fintype.card_fin] using h
  have he := congrArg Matrix.trace (Matrix.pow_eq_aeval_mod_charpoly A k)
  change (A^k).trace = (aeval A P).trace at he
  rw [he, aeval_eq_sum_range' hp]
  simp only [Matrix.trace_sum, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]
