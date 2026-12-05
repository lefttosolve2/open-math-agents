import OMAStatements.S_mo_334778

/-!
# Proof for MathOverflow 334778

Proves `OMA.S_mo_334778.main` by Cayley-Hamilton (`Matrix.aeval_self_charpoly A`):
dividing `X ^ k` by the monic characteristic polynomial `A.charpoly` leaves remainder
`P = X ^ k %ₘ A.charpoly`, so evaluating at `A` gives `A ^ k = aeval A P`.
Expanding `aeval A P` over `j < N` and applying `Matrix.trace` yields the stated
trace-power recurrence.
-/

open Polynomial

/-- Cayley-Hamilton trace reduction for arbitrary powers of `phaseMatrix`. -/
theorem OMA.solution : type_of% @OMA.S_mo_334778.main := by
  intro N M k β θ
  dsimp only
  set A := OMA.S_mo_334778.phaseMatrix N M β θ
  set P := (X : Polynomial ℂ) ^ k %ₘ A.charpoly
  have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : A.charpoly.natDegree = N :=
    (Matrix.charpoly_natDegree_eq_dim A).trans (Fintype.card_fin N)
  have hdiv : P + A.charpoly * ((X : Polynomial ℂ) ^ k /ₘ A.charpoly) = (X : Polynomial ℂ) ^ k :=
    Polynomial.modByMonic_add_div ((X : Polynomial ℂ) ^ k) A.charpoly
  have haeval : aeval A P = A ^ k := by
    have h := congrArg (aeval A) hdiv
    simp only [map_add, map_mul, map_pow, aeval_X, Matrix.aeval_self_charpoly A, zero_mul,
      add_zero] at h
    exact h
  by_cases hN : N = 0
  · subst hN
    have h0 : A ^ k = 0 := Subsingleton.elim _ _
    simp [h0]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hne1 : A.charpoly ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hdeg
      omega
    have hP_lt : P.natDegree < N := by
      rw [← hdeg]
      exact Polynomial.natDegree_modByMonic_lt _ hmon hne1
    have hsum : aeval A P = ∑ j ∈ Finset.range N, P.coeff j • A ^ j :=
      Polynomial.aeval_eq_sum_range' hP_lt A
    have htr : (∑ j ∈ Finset.range N, P.coeff j • A ^ j).trace =
        ∑ i : Fin N, ∑ j ∈ Finset.range N, P.coeff j * (A ^ j) i i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← haeval, hsum, htr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    rfl
