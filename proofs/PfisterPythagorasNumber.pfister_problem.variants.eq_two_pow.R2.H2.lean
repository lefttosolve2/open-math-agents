import OMAReductions.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2

/-! Cassels parity proof via complex root multiplicity for `1 + X^2`. -/

theorem OMA.solution :
    OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R2.H2 := by
  rintro ⟨f, hf⟩
  let R := MvPolynomial (Fin 1) ℝ
  let K := MvRatFunc (Fin 1) ℝ
  obtain ⟨P, Q, hQmem, hf0⟩ := IsFractionRing.div_surjective (A := R) (f 0)
  have hQ : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQmem
  have hQ_alg : algebraMap R K Q ≠ 0 := by
    intro h0
    exact hQ ((IsFractionRing.injective R K) (h0.trans (map_zero _).symm))
  have hf' : algebraMap R K (1 + MvPolynomial.X 0 * MvPolynomial.X 0) =
      (algebraMap R K P / algebraMap R K Q) * (algebraMap R K P / algebraMap R K Q) := by
    simpa only [Fin.sum_univ_one, ← hf0] using hf
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hQ_alg hQ_alg)] at hf'
  have hf'' : algebraMap R K ((1 + MvPolynomial.X 0 * MvPolynomial.X 0) * (Q * Q)) =
      algebraMap R K (P * P) := by
    simpa only [map_mul] using hf'
  have hpoly : (1 + MvPolynomial.X 0 * MvPolynomial.X 0) * (Q * Q) = P * P :=
    IsFractionRing.injective R K hf''
  let φ₀ : MvPolynomial (Fin 0) ℝ →+* ℂ :=
    (algebraMap ℝ ℂ).comp (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).toRingHom
  have hφ₀_inj : Function.Injective φ₀ :=
    (RingHom.injective (algebraMap ℝ ℂ)).comp
      (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).injective
  let ψ : R →+* Polynomial ℂ :=
    (Polynomial.mapRingHom φ₀).comp (MvPolynomial.finSuccEquiv ℝ 0).toRingHom
  have hψ_inj : Function.Injective ψ :=
    (Polynomial.map_injective φ₀ hφ₀_inj).comp (MvPolynomial.finSuccEquiv ℝ 0).injective
  have hψX : ψ (MvPolynomial.X 0) = Polynomial.X := by
    change Polynomial.map φ₀ (MvPolynomial.finSuccEquiv ℝ 0 (MvPolynomial.X 0)) = Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  let a : Polynomial ℂ := ψ P
  let b : Polynomial ℂ := ψ Q
  have hb : b ≠ 0 := by
    intro hb0
    exact hQ (hψ_inj (hb0.trans (map_zero ψ).symm))
  have hC : (1 + Polynomial.X * Polynomial.X) * (b * b) = a * a := by
    have := congrArg ψ hpoly
    simpa only [a, b, map_mul, map_add, map_one, hψX] using this
  have hfac : 1 + Polynomial.X * Polynomial.X =
      (Polynomial.X + Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C Complex.I) := by
    have hIsq : Complex.I * Complex.I = -1 := by simp [Complex.I_mul_I]
    calc 1 + Polynomial.X * Polynomial.X
        = Polynomial.X * Polynomial.X - Polynomial.C (Complex.I * Complex.I) := by
          rw [hIsq, map_neg, map_one]; ring
      _ = Polynomial.X * Polynomial.X - Polynomial.C Complex.I * Polynomial.C Complex.I := by
          rw [map_mul]
      _ = (Polynomial.X + Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C Complex.I) := by
          ring
  have h_not_root : ¬ Polynomial.IsRoot (Polynomial.X + Polynomial.C Complex.I) Complex.I := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      ← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h_plus_ne : Polynomial.X + Polynomial.C Complex.I ≠ 0 :=
    fun h0 => h_not_root (by simp [Polynomial.IsRoot, h0])
  have h_minus_ne : Polynomial.X - Polynomial.C Complex.I ≠ 0 :=
    Polynomial.X_sub_C_ne_zero Complex.I
  have h_quad_ne : (1 + Polynomial.X * Polynomial.X : Polynomial ℂ) ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero h_plus_ne h_minus_ne
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, mul_zero] at hC
    exact mul_ne_zero h_quad_ne (mul_ne_zero hb hb) hC
  have hmult_quad : Polynomial.rootMultiplicity Complex.I (1 + Polynomial.X * Polynomial.X) = 1 := by
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero h_plus_ne h_minus_ne),
      Polynomial.rootMultiplicity_eq_zero h_not_root, Polynomial.rootMultiplicity_X_sub_C_self]
  have hmult_eq := congrArg (Polynomial.rootMultiplicity Complex.I) hC
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h_quad_ne (mul_ne_zero hb hb)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hb hb),
    Polynomial.rootMultiplicity_mul (mul_ne_zero ha ha),
    hmult_quad] at hmult_eq
  omega
