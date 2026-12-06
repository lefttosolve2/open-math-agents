import OMAReductions.R_mo_234468_R1

/-!
Proof of `H2` for `mo-234468.R1`.
-/

open Polynomial

theorem OMA.solution : OMA.R_mo_234468_R1.H2 := by
  refine ⟨⟨by decide, ?_⟩, fun n hn => ?_⟩
  · have hdiv : Nat.divisors 3 = {1, 3} := by decide
    have hpoly : OMA.S_mo_234468.divisorPolynomial 3 = X * (X ^ (2 ^ 1) + 1) := by
      unfold OMA.S_mo_234468.divisorPolynomial
      rw [hdiv, Finset.sum_pair (by decide)]
      ring
    rw [hpoly]
    exact dvd_mul_left _ _
  · by_contra! hlt
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · have hdiv : Nat.divisors 1 = {1} := by decide
      have hpoly : OMA.S_mo_234468.divisorPolynomial 1 = X := by
        unfold OMA.S_mo_234468.divisorPolynomial
        rw [hdiv, Finset.sum_singleton, pow_one]
      have hdvd := hn.2
      rw [hpoly] at hdvd
      have hdeg := natDegree_le_of_dvd hdvd X_ne_zero
      norm_num [natDegree_X_pow_add_C] at hdeg
    · have hdiv : Nat.divisors 2 = {1, 2} := by decide
      have hpoly : OMA.S_mo_234468.divisorPolynomial 2 = X ^ 2 + X := by
        unfold OMA.S_mo_234468.divisorPolynomial
        rw [hdiv, Finset.sum_pair (by decide)]
        ring
      rcases hn.2 with ⟨q, hq⟩
      rw [hpoly] at hq
      have hev : (X ^ 2 + X : ℚ[X]).eval 1 = ((X ^ (2 ^ 1) + 1) * q).eval 1 :=
        congr_arg (eval 1) hq
      have hev0 : (X ^ 2 + X : ℚ[X]).eval 0 = ((X ^ (2 ^ 1) + 1) * q).eval 0 :=
        congr_arg (eval 0) hq
      simp at hev hev0
      have hq0 : q = C (q.eval 0) := by
        have hqne : q ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hq
          have := congr_arg (eval 1) hq
          norm_num at this
        have hdeg : (X ^ 2 + X : ℚ[X]).natDegree =
            (X ^ (2 ^ 1) + 1 : ℚ[X]).natDegree + q.natDegree := by
          rw [hq, natDegree_mul (by norm_num) hqne]
        have hd1 : (X ^ 2 + X : ℚ[X]).natDegree = 2 := by compute_degree!
        have hd2 : (X ^ (2 ^ 1) + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
        have hqd0 : q.natDegree = 0 := by omega
        exact eq_C_of_natDegree_eq_zero hqd0
      rw [hq0, hev0, C_0, mul_zero] at hq
      have := congr_arg (eval 1) hq
      norm_num at this
