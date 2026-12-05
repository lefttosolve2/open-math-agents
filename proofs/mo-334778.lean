import OMAStatements.S_mo_334778
import Mathlib

/-!
By the Cayley-Hamilton theorem the matrix is a root of its characteristic polynomial, so `A ^ k`
equals the value at `A` of the remainder of `X ^ k` modulo the characteristic polynomial. The
remainder has degree less than the size, and the trace is linear.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  have gen : ∀ (N k : ℕ) (B : Matrix (Fin N) (Fin N) ℂ),
      (B ^ k).trace = ∑ j ∈ Finset.range N,
        ((Polynomial.X : Polynomial ℂ) ^ k %ₘ B.charpoly).coeff j * (B ^ j).trace := by
    intro N k B
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Finset.range_zero, Finset.sum_empty]
      exact Matrix.trace_eq_zero_of_isEmpty _
    · have hmonic := Matrix.charpoly_monic B
      have hdeg : B.charpoly.natDegree = N := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hne : B.charpoly ≠ 1 := by
        intro h
        rw [h, Polynomial.natDegree_one] at hdeg
        omega
      have hlt : ((Polynomial.X : Polynomial ℂ) ^ k %ₘ B.charpoly).natDegree < N := by
        have h := Polynomial.natDegree_modByMonic_lt ((Polynomial.X : Polynomial ℂ) ^ k)
          hmonic hne
        rw [hdeg] at h
        exact h
      have hA : B ^ k =
          Polynomial.aeval B ((Polynomial.X : Polynomial ℂ) ^ k %ₘ B.charpoly) := by
        have h := congrArg (Polynomial.aeval B)
          (Polynomial.modByMonic_add_div ((Polynomial.X : Polynomial ℂ) ^ k) B.charpoly)
        rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero, map_pow,
          Polynomial.aeval_X] at h
        exact h.symm
      rw [hA, Polynomial.aeval_eq_sum_range' hlt, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.trace_smul, smul_eq_mul]
  intro N M k β θ
  exact gen N k (OMA.S_mo_334778.phaseMatrix N M β θ)
