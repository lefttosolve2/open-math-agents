import OMAStatements.S_mo_334778

open OMA.S_mo_334778

namespace OMA.P_mo_334778
end OMA.P_mo_334778

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  intro A P
  have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
  have hA : A ^ k = Polynomial.aeval A P := by
    have h := Polynomial.modByMonic_add_div (X ^ k : ℂ[X]) A.charpoly
    have h2 := congrArg (Polynomial.aeval A) h
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero] at h2
    simpa using h2.symm
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [Matrix.trace]
  · have hdeg : P.natDegree < N := by
      have h1 : P.degree < A.charpoly.degree := Polynomial.degree_modByMonic_lt _ hmon
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin] at h1
      by_cases hP : P = 0
      · rw [hP]; simpa using hN
      · exact (Polynomial.natDegree_lt_iff_degree_lt hP).2 h1
    rw [hA, Polynomial.aeval_eq_sum_range' hdeg, Matrix.trace_sum]
    simp [Matrix.trace_smul]
