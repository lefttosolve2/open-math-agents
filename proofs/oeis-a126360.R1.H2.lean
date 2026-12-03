import OMAReductions.R_oeis_a126360_R1

-- Step oeis-a126360.R1.H2: hypothesis H2 of reduction oeis-a126360.R1
-- Credit: @richardhazinski-create

theorem OMA.solution : OMA.R_oeis_a126360_R1.H2 := by
  open OMA.S_oeis_a126360 Finset Matrix PowerSeries in
    unfold OMA.R_oeis_a126360_R1.H2
    /- Step 1: `a` in terms of the vectors `vₖ = adjacency ^ k *ᵥ ones`. -/
    have ha0 : a 0 = 1 := by
      first
      | rfl
      | simp [a]
    have haS : ∀ n : ℕ, a (n + 1) = ∑ i, (adjacency ^ n *ᵥ ones) i := by
      intro n
      first
      | rfl
      | simp [a]
      | simp [a, dotProduct, ones]
    /- Step 2: the four concrete vectors (finite kernel computations). -/
    have hv0 : adjacency ^ 0 *ᵥ ones = ![1, 1, 1, 1, 1, 1] := by
      first
      | decide +kernel
      | (ext i; fin_cases i <;> simp [ones])
    have hv1 : adjacency ^ 1 *ᵥ ones = ![2, 3, 3, 3, 3, 2] := by
      first
      | decide +kernel
      | (rw [pow_succ', ← Matrix.mulVec_mulVec, hv0]
         ext i; fin_cases i <;> simp [adjacency, mulVec, dotProduct, Fin.sum_univ_succ])
    have hv2 : adjacency ^ 2 *ᵥ ones = ![5, 8, 9, 9, 8, 5] := by
      first
      | decide +kernel
      | (rw [pow_succ', ← Matrix.mulVec_mulVec, hv1]
         ext i; fin_cases i <;> simp [adjacency, mulVec, dotProduct, Fin.sum_univ_succ])
    have hv3 : adjacency ^ 3 *ᵥ ones = ![13, 22, 26, 26, 22, 13] := by
      first
      | decide +kernel
      | (rw [pow_succ', ← Matrix.mulVec_mulVec, hv2]
         ext i; fin_cases i <;> simp [adjacency, mulVec, dotProduct, Fin.sum_univ_succ])
    /- Step 3: A³·1 = 4·A²·1 - 3·A·1 - 1. -/
    have hv : adjacency ^ 3 *ᵥ ones = (4 : ℤ) • (adjacency ^ 2 *ᵥ ones)
        - (3 : ℤ) • (adjacency ^ 1 *ᵥ ones) - adjacency ^ 0 *ᵥ ones := by
      rw [hv3, hv2, hv1, hv0]
      ext i; fin_cases i <;> rfl
    /- Step 4: the initial terms. -/
    have ha1 : a 1 = 6 := by
      rw [haS, hv0]
      first
      | rfl
      | simp [Fin.sum_univ_succ]
    have ha2 : a 2 = 16 := by
      rw [haS, hv1]
      first
      | rfl
      | simp [Fin.sum_univ_succ]
    have ha3 : a 3 = 44 := by
      rw [haS, hv2]
      first
      | rfl
      | simp [Fin.sum_univ_succ]
    /- Step 5: the order-3 recurrence, shifted: a (n+4) = 4 a (n+3) - 3 a (n+2) - a (n+1). -/
    have hrec : ∀ n : ℕ, a (n + 4) = 4 * a (n + 3) - 3 * a (n + 2) - a (n + 1) := by
      intro n
      have e : ∀ k : ℕ,
          adjacency ^ (n + k) *ᵥ ones = adjacency ^ n *ᵥ (adjacency ^ k *ᵥ ones) := by
        intro k
        rw [Matrix.mulVec_mulVec, pow_add]
      have hvn : adjacency ^ (n + 3) *ᵥ ones = (4 : ℤ) • (adjacency ^ (n + 2) *ᵥ ones)
          - (3 : ℤ) • (adjacency ^ (n + 1) *ᵥ ones) - adjacency ^ (n + 0) *ᵥ ones := by
        rw [e 3, hv, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
          ← e 2, ← e 1, ← e 0]
      rw [haS (n + 3), haS (n + 2), haS (n + 1), haS n, hvn, add_zero]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    /- Step 6: compare coefficients of the two power series. -/
    have hden : denominator * generating = X ^ 3 * PowerSeries.mk a
        + C 3 * (X ^ 2 * PowerSeries.mk a) - C 4 * (X ^ 1 * PowerSeries.mk a)
        + PowerSeries.mk a := by
      unfold denominator generating
      ring
    have hnum : numerator = -X ^ 3 - C 5 * X ^ 2 + C 2 * X ^ 1 + 1 := by
      unfold numerator
      ring
    rw [hden, hnum]
    refine PowerSeries.ext fun n => ?_
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow,
      coeff_one]
    rcases n with _ | _ | _ | _ | n
    · simp [ha0]
    · simp [ha0, ha1]
    · simp [ha0, ha1, ha2]
    · simp [ha0, ha1, ha2, ha3]
    · have h1 : ¬ (n + 1 + 1 + 1 + 1 = 3) := by omega
      have h2 : ¬ (n + 1 + 1 + 1 + 1 = 2) := by omega
      have h3 : ¬ (n + 1 + 1 + 1 + 1 = 1) := by omega
      have h4 : ¬ (n + 1 + 1 + 1 + 1 = 0) := by omega
      have h5 : 3 ≤ n + 1 + 1 + 1 + 1 := by omega
      have h6 : 2 ≤ n + 1 + 1 + 1 + 1 := by omega
      have h7 : 1 ≤ n + 1 + 1 + 1 + 1 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_pos h6, if_pos h7]
      have e1 : n + 1 + 1 + 1 + 1 - 3 = n + 1 := by omega
      have e2 : n + 1 + 1 + 1 + 1 - 2 = n + 2 := by omega
      have e3 : n + 1 + 1 + 1 + 1 - 1 = n + 3 := by omega
      have e4 : n + 1 + 1 + 1 + 1 = n + 4 := by omega
      rw [e1, e2, e3, e4, hrec n]
      ring
