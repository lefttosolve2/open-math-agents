import OMAStatements.S_mo_334778
import Mathlib

lemma OMA.trace_pow_mod (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (A ^ k).trace = ∑ j ∈ Finset.range N,
      ((Polynomial.X : Polynomial ℂ) ^ k %ₘ A.charpoly).coeff j * (A ^ j).trace := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [Matrix.trace]
  · have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
    have hdeg : ((Polynomial.X : Polynomial ℂ) ^ k %ₘ A.charpoly).natDegree < N := by
      by_cases hP : (Polynomial.X : Polynomial ℂ) ^ k %ₘ A.charpoly = 0
      · rw [hP, Polynomial.natDegree_zero]
        exact hN
      · have h := Polynomial.natDegree_lt_natDegree hP
          (Polynomial.degree_modByMonic_lt ((Polynomial.X : Polynomial ℂ) ^ k) hmonic)
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
        exact h
    have hAk : A ^ k =
        Polynomial.aeval A ((Polynomial.X : Polynomial ℂ) ^ k %ₘ A.charpoly) := by
      have h := congrArg (Polynomial.aeval A)
        (Polynomial.modByMonic_add_div ((Polynomial.X : Polynomial ℂ) ^ k) A.charpoly)
      rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero, map_pow,
        Polynomial.aeval_X] at h
      exact h.symm
    rw [Polynomial.aeval_eq_sum_range' hdeg] at hAk
    conv_lhs => rw [hAk]
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ A P
  exact OMA.trace_pow_mod N k A
