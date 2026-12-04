import OMAStatements.S_mo_334778

namespace OMA.P_mo_334778

open OMA.S_mo_334778 Polynomial

theorem solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  dsimp only
  by_cases hN0 : N = 0
  · subst hN0
    simp [Matrix.trace]
  set A := phaseMatrix N M β θ
  set P := (X : Polynomial ℂ) ^ k %ₘ A.charpoly
  have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg_char : A.charpoly.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdiv : (X : Polynomial ℂ) ^ k = A.charpoly * ((X : Polynomial ℂ) ^ k /ₘ A.charpoly) + P := by
    have h := Polynomial.modByMonic_add_div ((X : Polynomial ℂ) ^ k) A.charpoly
    exact h.symm.trans (add_comm _ _)
  have haeval : A ^ k = aeval A P := by
    have h := congrArg (aeval A) hdiv
    simp only [map_pow, aeval_X, map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul,
      zero_add] at h
    exact h
  have hP_deg : P.natDegree < N := by
    by_cases hP0 : P = 0
    · rw [hP0, natDegree_zero]; omega
    · have hlt : P.degree < A.charpoly.degree := Polynomial.degree_modByMonic_lt _ hmon
      rw [degree_eq_natDegree hP0, degree_eq_natDegree hmon.ne_zero, hdeg_char] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hP_eq : aeval A P = ∑ j ∈ Finset.range N, P.coeff j • A ^ j :=
    aeval_eq_sum_range' hP_deg A
  rw [haeval, hP_eq, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]

end OMA.P_mo_334778

theorem OMA.solution : type_of% @OMA.S_mo_334778.main :=
  OMA.P_mo_334778.solution
