import OMAStatements.S_mo_334778
import Mathlib

open Polynomial in
theorem OMA.gen_334778 (N k : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (A ^ k).trace = ∑ j ∈ Finset.range N,
      ((X : Polynomial ℂ) ^ k %ₘ A.charpoly).coeff j * (A ^ j).trace := by
  set P := (X : Polynomial ℂ) ^ k %ₘ A.charpoly with hP
  have hm : A.charpoly.Monic := A.charpoly_monic
  have h1 : aeval A ((X : ℂ[X]) ^ k) = aeval A P := by
    have e := modByMonic_add_div ((X : ℂ[X]) ^ k) A.charpoly
    rw [← e, map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
  have h2 : aeval A P = ∑ j ∈ Finset.range N, P.coeff j • A ^ j := by
    by_cases hN : N = 0
    · subst hN; simp [Subsingleton.elim (aeval A P) 0]
    · apply aeval_eq_sum_range'
      have := natDegree_modByMonic_lt ((X : ℂ[X]) ^ k) hm (by
        intro h; have := congrArg natDegree h; simp [Matrix.charpoly_natDegree_eq_dim] at this; omega)
      simpa [Matrix.charpoly_natDegree_eq_dim] using this
  simp only [map_pow, aeval_X] at h1
  rw [h1, h2, Matrix.trace_sum]
  simp [Matrix.trace_smul]

theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  exact OMA.gen_334778 N k _
