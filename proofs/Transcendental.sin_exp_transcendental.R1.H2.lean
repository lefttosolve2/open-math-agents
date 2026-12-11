import OMAReductions.R_Transcendental_sin_exp_transcendental_R1

namespace SinExpH2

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

private lemma exp_quartic_eq (x : ℝ) :
    let z : ℂ := Complex.exp (Complex.I * (x : ℂ))
    z ^ 4 + (4 * (Real.sin x : ℂ) ^ 2 - 2) * z ^ 2 + 1 = 0 := by
  intro z
  have hz_eq : z = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    dsimp only [z]
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have hcs : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  have hz2 : z ^ 2 - 1 = 2 * (Real.sin x : ℂ) * Complex.I * z := by
    rw [hz_eq]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination hcs - (Real.sin x : ℂ) ^ 2 * hI2
  have hsq := congrArg (fun u : ℂ => u ^ 2) hz2
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination hsq + (4 * (Real.sin x : ℂ) ^ 2 * z ^ 2) * hI2

end SinExpH2

theorem OMA.solution : OMA.R_Transcendental_sin_exp_transcendental_R1.H2 := by
  intro x hx0 hxpi hdeg2 halgSin
  let z : ℂ := Complex.exp (Complex.I * (x : ℂ))
  have hz_trans : Transcendental ℚ z := by
    intro halgZ
    obtain ⟨Q, hQ0, hQz⟩ := halgZ
    obtain ⟨P, hP0, D, _, hmap⟩ := SinExpH2.exists_int_poly_of_rat_poly Q hQ0
    have hPz : Polynomial.aeval z P = 0 := by
      have h1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = Polynomial.aeval z P := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [← h1, hmap, map_mul, Polynomial.aeval_C, hQz, mul_zero]
    by_cases h0 : P.natDegree = 0
    · have hPC := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [hPC] at hPz hP0
      rw [Polynomial.aeval_C] at hPz
      simp only [eq_intCast, Int.cast_eq_zero] at hPz
      exact hP0 (by rw [hPz, map_zero])
    · by_cases h1 : P.natDegree = 1
      · have hP1 : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, h1]
          simp [Finset.sum_range_succ, add_comm]
        have hlc : P.coeff 1 ≠ 0 := by
          rw [← h1]
          exact Polynomial.leadingCoeff_ne_zero.mpr hP0
        rw [hP1] at hPz
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hPz
        simp only [eq_intCast] at hPz
        have him := congrArg Complex.im hPz
        have hzim : z.im = Real.sin x := by
          dsimp only [z]
          rw [mul_comm, Complex.exp_mul_I]
          simp [Complex.sin_ofReal_re]
        simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero, Complex.zero_im, hzim] at him
        have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
        have hlcR : (P.coeff 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hlc
        exact (mul_ne_zero hlcR hsin_pos.ne') him
      · exact hdeg2 P hP0 (by omega) hPz
  apply hz_trans
  have hsin_algC : IsAlgebraic ℚ (Real.sin x : ℂ) := by
    obtain ⟨Q, hQ0, hQs⟩ := halgSin
    refine ⟨Q, hQ0, ?_⟩
    change Polynomial.aeval ((algebraMap ℝ ℂ) (Real.sin x)) Q = 0
    rw [Polynomial.aeval_algebraMap_apply, hQs, map_zero]
  have hsin_int : IsIntegral ℚ (Real.sin x : ℂ) := hsin_algC.isIntegral
  let A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ({(Real.sin x : ℂ)} : Set ℂ)
  have : Algebra.IsIntegral ℚ A := by
    have hfin : Module.Finite ℚ A :=
      Algebra.finite_adjoin_simple_of_isIntegral hsin_int
    exact Algebra.IsIntegral.of_finite ℚ A
  let sA : A := ⟨(Real.sin x : ℂ), Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let qA : Polynomial A :=
    Polynomial.X ^ 4 + Polynomial.C (4 * sA ^ 2 - 2) * Polynomial.X ^ 2 + 1
  have hqA_monic : qA.Monic := by
    dsimp only [qA]
    have hdeg1 : (Polynomial.C (4 * sA ^ 2 - 2) * Polynomial.X ^ 2).degree < (Polynomial.X ^ 4 : Polynomial A).degree := by
      rw [Polynomial.degree_X_pow]
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
    have hdeg2' : (1 : Polynomial A).degree < (Polynomial.X ^ 4 + Polynomial.C (4 * sA ^ 2 - 2) * Polynomial.X ^ 2).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]
      exact (Polynomial.degree_one_le).trans_lt (by norm_num)
    exact ((Polynomial.monic_X_pow 4).add_of_left hdeg1).add_of_left hdeg2'
  have hz_intA : IsIntegral A z := by
    refine ⟨qA, hqA_monic, ?_⟩
    dsimp only [qA]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_one]
    exact SinExpH2.exp_quartic_eq x
  have hz_intQ : IsIntegral ℚ z := isIntegral_trans (R := ℚ) (A := A) z hz_intA
  exact hz_intQ.isAlgebraic
