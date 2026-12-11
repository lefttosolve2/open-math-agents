import OMAReductions.R_Transcendental_rlog_rlog_two_transcendental_R1

namespace RlogRlogTwoH1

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

private lemma transcendental_of_no_deg2 (x : ℝ)
    (hnotrat : ∀ q : ℚ, (q : ℝ) ≠ x)
    (hdeg2 : ∀ P : Polynomial ℤ, P ≠ 0 → 2 ≤ P.natDegree → Polynomial.aeval x P ≠ 0) :
    Transcendental ℚ x := by
  intro halg
  obtain ⟨Q, hQ0, hQx⟩ := halg
  obtain ⟨P, hP0, D, _, hmap⟩ := exists_int_poly_of_rat_poly Q hQ0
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
      apply hnotrat q
      have hlcR : (P.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hlc
      dsimp only [q]
      push_cast
      rw [div_eq_iff hlcR]
      linarith
    · exact hdeg2 P hP0 (by omega) hPx

end RlogRlogTwoH1

theorem OMA.solution : OMA.R_Transcendental_rlog_rlog_two_transcendental_R1.H1 := by
  refine ⟨?_, RlogRlogTwoH1.transcendental_of_no_deg2⟩
  rw [Real.exp_log (Real.log_pos (by norm_num)), Real.exp_log (by norm_num)]
