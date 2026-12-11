import OMAReductions.R_RiemannZetaValues_transcendental_three_R1

namespace Zeta3H1

private lemma exists_int_poly_of_rat_poly (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ ∃ D : ℕ, 0 < D ∧
      P.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * Q := by
  let D : ℕ := ∏ i ∈ Q.support, (Q.coeff i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (Q.coeff i).den_pos)
  let c : ℕ → ℤ := fun i =>
    if i ∈ Q.support then (Q.coeff i).num * ((D / (Q.coeff i).den : ℕ) : ℤ) else 0
  have hc : ∀ i : ℕ, (c i : ℚ) = (D : ℚ) * Q.coeff i := by
    intro i
    dsimp only [c]
    split_ifs with hi
    · have hdvd : (Q.coeff i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (Q.coeff j).den) hi
      have hmul : (D / (Q.coeff i).den) * (Q.coeff i).den = D := Nat.div_mul_cancel hdvd
      have hmulQ : ((D / (Q.coeff i).den : ℕ) : ℚ) * ((Q.coeff i).den : ℚ) = (D : ℚ) := by
        exact_mod_cast hmul
      rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num (Q.coeff i), ← hmulQ]
      ring
    · have h0 : Q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
  let P : Polynomial ℤ := ∑ i ∈ Q.support, Polynomial.monomial i (c i)
  have hmap : P.map (algebraMap ℤ ℚ) = Polynomial.C (D : ℚ) * Q := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast]
    have hPn : P.coeff n = if n ∈ Q.support then c n else 0 := by
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
    rw [hPn]
    split_ifs with hn
    · exact hc n
    · have h0 : Q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      simp [h0]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hmap
    have hD0 : Polynomial.C (D : ℚ) ≠ 0 := by
      rw [ne_eq, Polynomial.C_eq_zero]
      exact Nat.cast_ne_zero.mpr hD.ne'
    exact (mul_ne_zero hD0 hQ) hmap.symm
  exact ⟨P, hP0, D, hD, hmap⟩

end Zeta3H1

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R1.H1 := by
  constructor
  · have hre : 1 < (3 : ℂ).re := by norm_num
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, Complex.ofReal_tsum]
    congr 1
    funext n
    push_cast
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  · intro x hirr hdeg2 halg
    obtain ⟨Q, hQ0, hQxC⟩ := halg
    have hQx : Polynomial.aeval x Q = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero, ← hQxC]
      change (algebraMap ℝ ℂ) (Polynomial.aeval x Q) = Polynomial.aeval ((algebraMap ℝ ℂ) x) Q
      rw [← Polynomial.aeval_algebraMap_apply]
    obtain ⟨P, hP0, D, _, hmap⟩ := Zeta3H1.exists_int_poly_of_rat_poly Q hQ0
    have hPx : Polynomial.aeval x P = 0 := by
      have h1 : Polynomial.aeval x (P.map (algebraMap ℤ ℚ)) = Polynomial.aeval x P := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [← h1, hmap, map_mul, Polynomial.aeval_C, hQx, mul_zero]
    by_cases h0 : P.natDegree = 0
    · have hPC := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [hPC] at hPx hP0
      rw [Polynomial.aeval_C] at hPx
      simp only [eq_intCast, Int.cast_eq_zero] at hPx
      exact hP0 (by rw [hPx, map_zero])
    · by_cases h1 : P.natDegree = 1
      · have hP1 : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, h1]
          simp [Finset.sum_range_succ, add_comm]
        have hlc : P.coeff 1 ≠ 0 := by
          rw [← h1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hP0
        rw [hP1] at hPx
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hPx
        simp only [eq_intCast] at hPx
        let q : ℚ := -(P.coeff 0 : ℚ) / (P.coeff 1 : ℚ)
        apply hirr
        refine ⟨q, ?_⟩
        have hlcR : (P.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hlc
        dsimp only [q]
        push_cast
        rw [div_eq_iff hlcR]
        linarith
      · exact hdeg2 P hP0 (by omega) hPx
