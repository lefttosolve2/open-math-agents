import OMAStatements.S_mo_14269

open OMA.S_mo_14269 in
theorem OMA.solution : type_of% @OMA.S_mo_14269.main := by
  have hPauli : ∀ j : Fin 3, Matrix.conjTranspose (pauli j) = pauli j ∧ pauli j * pauli j = 1 := by
    intro j
    fin_cases j <;>
      refine ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [pauli],
              by ext a b; fin_cases a <;> fin_cases b <;>
                simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h01 : pauli 0 * pauli 1 = Complex.I • pauli 2 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have h12 : pauli 1 * pauli 2 = Complex.I • pauli 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have h20 : pauli 2 * pauli 0 = Complex.I • pauli 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have ha01 : pauli 0 * pauli 1 = -(pauli 1 * pauli 0) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have ha12 : pauli 1 * pauli 2 = -(pauli 2 * pauli 1) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have ha20 : pauli 2 * pauli 0 = -(pauli 0 * pauli 2) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  have hSym : ∀ ξ : Fin 3 → ℝ,
      Matrix.conjTranspose (diracSymbol ξ) = diracSymbol ξ ∧
      diracSymbol ξ * diracSymbol ξ =
        ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro ξ
    refine ⟨?_, ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [diracSymbol, pauli, Fin.sum_univ_three]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [diracSymbol, pauli, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two,
          Complex.ofReal_add, Complex.ofReal_pow]
      · linear_combination -(ξ 1 : ℂ) ^ 2 * Complex.I_sq
      · ring
      · ring
      · linear_combination -(ξ 1 : ℂ) ^ 2 * Complex.I_sq
  refine ⟨⟨hPauli, h01, h12, h20, ha01, ha12, ha20, hSym⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Part 2a: Action of D_a on Fourier spinor modes
    intro a k v x
    have hpd : ∀ j : Fin 3,
        partialDeriv j (fourierSpinor k v) x =
          (Complex.I * (k j : ℂ)) • fourierSpinor k v x := by
      intro j
      ext b
      unfold partialDeriv fourierSpinor
      simp only [Pi.smul_apply, smul_eq_mul]
      have hsum : ∀ t : ℝ,
          Complex.I * ∑ l : Fin 3, ((k l : ℝ) * Function.update x j t l : ℂ) =
            (Complex.I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ) -
              Complex.I * (k j : ℂ) * (x j : ℂ)) +
              (Complex.I * (k j : ℂ)) * (t : ℂ) := by
        intro t
        have hfin : ∑ l : Fin 3, ((k l : ℝ) * Function.update x j t l : ℂ) =
            (∑ l : Fin 3, ((k l : ℝ) * x l : ℂ)) - (k j : ℂ) * (x j : ℂ) +
              (k j : ℂ) * (t : ℂ) := by
          fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
        rw [hfin]
        ring
      have hderiv_arg :
          HasDerivAt (fun t : ℝ => Complex.I * ∑ l : Fin 3,
              ((k l : ℝ) * Function.update x j t l : ℂ))
            (Complex.I * (k j : ℂ)) (x j) := by
        have h1 : HasDerivAt (fun t : ℝ =>
            (Complex.I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ) -
              Complex.I * (k j : ℂ) * (x j : ℂ)) +
              (Complex.I * (k j : ℂ)) * (t : ℂ))
            (Complex.I * (k j : ℂ)) (x j) := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := x j)).const_mul
            (Complex.I * (k j : ℂ))).const_add
            (Complex.I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ) -
              Complex.I * (k j : ℂ) * (x j : ℂ))
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hsum)
      have hderiv_exp :
          HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ∑ l : Fin 3,
              ((k l : ℝ) * Function.update x j t l : ℂ)) * v b)
            (Complex.exp (Complex.I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ)) *
              (Complex.I * (k j : ℂ)) * v b) (x j) := by
        have := (hderiv_arg.cexp).mul_const (v b)
        simpa [Function.update_eq_self] using this
      rw [hderiv_exp.deriv]
      ring
    unfold spinCDirac
    ext b
    simp only [hpd, fourierSpinor, diracSymbol, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcoeff : ∀ j : Fin 3,
        (-Complex.I) • ((Complex.I * (k j : ℂ)) •
            (Complex.exp (Complex.I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ)) • v)) +
          (a j : ℂ) • (Complex.exp (Complex.I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ)) • v) =
          (Complex.exp (Complex.I * ∑ l : Fin 3, ((k l : ℝ) * x l : ℂ)) *
            (((k j : ℝ) + a j : ℝ) : ℂ)) • v := by
      intro j
      ext c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_intCast]
      ring_nf
      simp [Complex.I_sq]
    simp_rw [hcoeff, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · -- Part 2b: Eigenvalues ±|ξ| and explicit nonzero orthogonal eigenvectors of H(ξ)
    intro ξ
    dsimp only
    set r : ℝ := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
    have hr_sq : r ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    refine ⟨?_, ?_⟩
    · intro c v hv hcv
      have hsq : Matrix.mulVec (diracSymbol ξ * diracSymbol ξ) v = (c ^ 2) • v := by
        rw [← Matrix.mulVec_mulVec, hcv, Matrix.mulVec_smul, hcv, smul_smul, sq]
      rw [(hSym ξ).2, Matrix.smul_mulVec, Matrix.one_mulVec, ← hr_sq] at hsq
      have hzero : (c ^ 2 - (r : ℂ) ^ 2) • v = 0 := by
        rw [sub_smul, ← hsq]
        simp [Complex.ofReal_pow]
      have hscalar : c ^ 2 - (r : ℂ) ^ 2 = 0 := by
        by_contra hne
        exact hv ((smul_eq_zero.mp hzero).resolve_left hne)
      have hfac : (c - (r : ℂ)) * (c + (r : ℂ)) = 0 := by
        calc (c - (r : ℂ)) * (c + (r : ℂ)) = c ^ 2 - (r : ℂ) ^ 2 := by ring
        _ = 0 := hscalar
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · by_cases hzr : ξ 2 + r = 0
      · have hξ2 : ξ 2 = -r := eq_neg_of_add_eq_zero_left hzr
        have h01_sq : ξ 0 ^ 2 + ξ 1 ^ 2 = 0 := by
          have hsq2 : ξ 2 ^ 2 = r ^ 2 := by rw [hξ2]; ring
          linarith [hr_sq, hsq2]
        have hξ0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        have hξ1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        refine ⟨![0, 1], ![1, 0], ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact one_ne_zero (congrFun h 1)
        · intro h; exact one_ne_zero (congrFun h 0)
        · simp
        · ext a; fin_cases a <;>
            simp [diracSymbol, pauli, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two, hξ0, hξ1, hξ2]
        · ext a; fin_cases a <;>
            simp [diracSymbol, pauli, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two, hξ0, hξ1, hξ2]
      · let vp : Fin 2 → ℂ := ![(ξ 2 + r : ℂ), (ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)]
        let vm : Fin 2 → ℂ := ![-(ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ), (ξ 2 + r : ℂ)]
        have hzrC : ((ξ 2 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzr
        have hr_sqC : ((r : ℂ) ^ 2) = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 := by
          exact_mod_cast hr_sq
        refine ⟨vp, vm, ?_, ?_, ?_, ?_, ?_⟩
        · intro h
          have := congrFun h 0
          simp [vp] at this
          exact hzrC (by simpa [Complex.ofReal_add] using this)
        · intro h
          have := congrFun h 1
          simp [vm] at this
          exact hzrC (by simpa [Complex.ofReal_add] using this)
        · simp only [vp, vm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          ring
        · ext a
          fin_cases a
          · simp [vp, diracSymbol, pauli, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two]
            ring_nf
            simp only [Complex.I_sq]
            linear_combination -hr_sqC
          · simp [vp, diracSymbol, pauli, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two]
            ring
        · ext a
          fin_cases a
          · simp [vm, diracSymbol, pauli, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two]
            ring
          · simp [vm, diracSymbol, pauli, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two]
            ring_nf
            simp only [Complex.I_sq]
            linear_combination hr_sqC
  · -- Part 3: Gauge invariance D_{α + dφ}(e^{-iφ} ψ) = e^{-iφ} D_α ψ
    intro α φ dφ ψ x hφ hψ
    have hpd : ∀ j : Fin 3,
        (-Complex.I) • partialDeriv j (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x +
          ((α x j + dφ j : ℝ) : ℂ) • (Complex.exp (-Complex.I * (φ x : ℂ)) • ψ x) =
          Complex.exp (-Complex.I * (φ x : ℂ)) •
            ((-Complex.I) • partialDeriv j ψ x + (α x j : ℂ) • ψ x) := by
      intro j
      ext a
      unfold partialDeriv
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (φ (Function.update x j t) : ℂ))
          (-Complex.I * (dφ j : ℂ)) (x j) :=
        ((hφ j).ofReal_comp).const_mul (-Complex.I)
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (Function.update x j t) : ℂ)))
          (Complex.exp (-Complex.I * (φ x : ℂ)) * (-Complex.I * (dφ j : ℂ))) (x j) := by
        simpa [Function.update_eq_self] using h1.cexp
      have h3 : HasDerivAt (fun t : ℝ => ψ (Function.update x j t) a)
          (deriv (fun t : ℝ => ψ (Function.update x j t) a) (x j)) (x j) :=
        (hψ j a).hasDerivAt
      have hprod : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (φ (Function.update x j t) : ℂ)) *
            ψ (Function.update x j t) a)
          ((Complex.exp (-Complex.I * (φ x : ℂ)) * (-Complex.I * (dφ j : ℂ))) *
              ψ (Function.update x j (x j)) a +
            Complex.exp (-Complex.I * (φ (Function.update x j (x j)) : ℂ)) *
              deriv (fun t : ℝ => ψ (Function.update x j t) a) (x j)) (x j) := h2.mul h3
      have hval : deriv (fun t : ℝ => Complex.exp (-Complex.I * (φ (Function.update x j t) : ℂ)) *
            ψ (Function.update x j t) a) (x j) =
          Complex.exp (-Complex.I * (φ x : ℂ)) * (-Complex.I * (dφ j : ℂ)) * ψ x a +
            Complex.exp (-Complex.I * (φ x : ℂ)) *
              deriv (fun t : ℝ => ψ (Function.update x j t) a) (x j) := by
        simpa [Function.update_eq_self] using hprod.deriv
      rw [hval, Complex.ofReal_add]
      ring_nf
      simp [Complex.I_sq]
    unfold spinCDirac
    simp_rw [hpd, Matrix.mulVec_smul, ← Finset.smul_sum]
  · -- Part 4: Non-closed 1-form 1D Lichnerowicz–Schrödinger reduction
    intro f g f' g' k₁ k₂ u u' u'' x hf hg hu hu'
    dsimp only
    set α : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => ![0, f (y 0), g (y 0)]
    set E : (Fin 3 → ℝ) → ℂ := fun y =>
      Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ)))
    set ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ) := fun y => E y • u (y 0)
    set A : Matrix (Fin 2) (Fin 2) ℂ :=
      ((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1
    refine ⟨?_, ?_, ?_⟩
    · -- A is Hermitian
      ext a b
      fin_cases a <;> fin_cases b <;> simp [A, pauli]
    · -- Curvature part vanishes iff f' = 0 ∧ g' = 0
      constructor
      · intro hcurv
        have h00 := congrFun (congrFun hcurv 0) 0
        have h10 := congrFun (congrFun hcurv 1) 0
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, pauli,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h00 h10
        have hf0 : f' = 0 := Complex.ofReal_eq_zero.mp h00
        have hg0 : g' = 0 := by
          have hgC : (g' : ℂ) = 0 := (mul_eq_zero.mp h10).resolve_right Complex.I_ne_zero
          exact Complex.ofReal_eq_zero.mp hgC
        exact ⟨hf0, hg0⟩
      · rintro ⟨rfl, rfl⟩
        simp
    · -- Exact Lichnerowicz–Schrödinger identity D_α² ψ(x) = E(x) • (-u''(x₀) + A u(x₀))
      let w : ℝ → Fin 2 → ℂ := fun t =>
        Matrix.mulVec (pauli 0) ((-Complex.I) • u' t) +
          ((k₁ : ℂ) + (f t : ℂ)) • Matrix.mulVec (pauli 1) (u t) +
          ((k₂ : ℂ) + (g t : ℂ)) • Matrix.mulVec (pauli 2) (u t)
      have hDψ : ∀ y : Fin 3 → ℝ, spinCDirac α ψ y = E y • w (y 0) := by
        intro y
        have hp0 : partialDeriv 0 ψ y = E y • u' (y 0) := by
          ext a
          unfold partialDeriv
          have hd : HasDerivAt (fun t : ℝ => E y * u t a) (E y * u' (y 0) a) (y 0) :=
            (hu (y 0) a).const_mul (E y)
          have heq : (fun t : ℝ => ψ (Function.update y 0 t) a) = fun t : ℝ => E y * u t a := by
            funext t
            simp [ψ, E]
          rw [heq, hd.deriv]
          rfl
        have hp1 : partialDeriv 1 ψ y = (Complex.I * (k₁ : ℂ)) • (E y • u (y 0)) := by
          ext a
          unfold partialDeriv
          have harg : HasDerivAt (fun t : ℝ =>
              Complex.I * ((k₁ : ℂ) * (t : ℂ) + (k₂ : ℂ) * (y 2 : ℂ)))
              (Complex.I * (k₁ : ℂ)) (y 1) := by
            have h1 : HasDerivAt (fun t : ℝ =>
                Complex.I * (k₂ : ℂ) * (y 2 : ℂ) + (Complex.I * (k₁ : ℂ)) * (t : ℂ))
                (Complex.I * (k₁ : ℂ)) (y 1) := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := y 1)).const_mul
                (Complex.I * (k₁ : ℂ))).const_add (Complex.I * (k₂ : ℂ) * (y 2 : ℂ))
            exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
          have hd := (harg.cexp).mul_const (u (y 0) a)
          have heq : (fun t : ℝ => ψ (Function.update y 1 t) a) =
              fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * (t : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) *
                u (y 0) a := by
            funext t
            simp [ψ, E]
          rw [heq, hd.deriv]
          simp only [E, Pi.smul_apply, smul_eq_mul]
          ring
        have hp2 : partialDeriv 2 ψ y = (Complex.I * (k₂ : ℂ)) • (E y • u (y 0)) := by
          ext a
          unfold partialDeriv
          have harg : HasDerivAt (fun t : ℝ =>
              Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (t : ℂ)))
              (Complex.I * (k₂ : ℂ)) (y 2) := by
            have h1 : HasDerivAt (fun t : ℝ =>
                Complex.I * (k₁ : ℂ) * (y 1 : ℂ) + (Complex.I * (k₂ : ℂ)) * (t : ℂ))
                (Complex.I * (k₂ : ℂ)) (y 2) := by
              simpa using ((Complex.ofRealCLM.hasDerivAt (x := y 2)).const_mul
                (Complex.I * (k₂ : ℂ))).const_add (Complex.I * (k₁ : ℂ) * (y 1 : ℂ))
            exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
          have hd := (harg.cexp).mul_const (u (y 0) a)
          have heq : (fun t : ℝ => ψ (Function.update y 2 t) a) =
              fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (t : ℂ))) *
                u (y 0) a := by
            funext t
            simp [ψ, E]
          rw [heq, hd.deriv]
          simp only [E, Pi.smul_apply, smul_eq_mul]
          ring
        unfold spinCDirac
        rw [Fin.sum_univ_three, hp0, hp1, hp2]
        ext a
        simp only [w, α, ψ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.ofReal_zero, zero_smul, add_zero, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have hv1 : (-Complex.I) • ((Complex.I * (k₁ : ℂ)) • (E y • u (y 0))) +
            (f (y 0) : ℂ) • (E y • u (y 0)) =
            (E y * ((k₁ : ℂ) + (f (y 0) : ℂ))) • u (y 0) := by
          ext c
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf; simp [Complex.I_sq]
        have hv2 : (-Complex.I) • ((Complex.I * (k₂ : ℂ)) • (E y • u (y 0))) +
            (g (y 0) : ℂ) • (E y • u (y 0)) =
            (E y * ((k₂ : ℂ) + (g (y 0) : ℂ))) • u (y 0) := by
          ext c
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf; simp [Complex.I_sq]
        have hα2 : (![0, f (y 0), g (y 0)] : Fin 3 → ℝ) 2 = g (y 0) := rfl
        rw [hα2, hv1, hv2, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      let w' : Fin 2 → ℂ :=
        Matrix.mulVec (pauli 0) ((-Complex.I) • u'' (x 0)) +
          (f' : ℂ) • Matrix.mulVec (pauli 1) (u (x 0)) +
          ((k₁ : ℂ) + (f (x 0) : ℂ)) • Matrix.mulVec (pauli 1) (u' (x 0)) +
          (g' : ℂ) • Matrix.mulVec (pauli 2) (u (x 0)) +
          ((k₂ : ℂ) + (g (x 0) : ℂ)) • Matrix.mulVec (pauli 2) (u' (x 0))
      have hw_deriv : ∀ a : Fin 2, HasDerivAt (fun t : ℝ => w t a) (w' a) (x 0) := by
        intro a
        have hfC : HasDerivAt (fun t : ℝ => (k₁ : ℂ) + (f t : ℂ)) (f' : ℂ) (x 0) :=
          (hf.ofReal_comp).const_add (k₁ : ℂ)
        have hgC : HasDerivAt (fun t : ℝ => (k₂ : ℂ) + (g t : ℂ)) (g' : ℂ) (x 0) :=
          (hg.ofReal_comp).const_add (k₂ : ℂ)
        fin_cases a
        · have hterm0 : HasDerivAt (fun t : ℝ => (-Complex.I) * u' t 1)
              ((-Complex.I) * u'' (x 0) 1) (x 0) := (hu' 1).const_mul (-Complex.I)
          have hterm1 : HasDerivAt (fun t : ℝ => ((k₁ : ℂ) + (f t : ℂ)) * ((-Complex.I) * u t 1))
              ((f' : ℂ) * ((-Complex.I) * u (x 0) 1) +
                ((k₁ : ℂ) + (f (x 0) : ℂ)) * ((-Complex.I) * u' (x 0) 1)) (x 0) :=
            hfC.mul ((hu (x 0) 1).const_mul (-Complex.I))
          have hterm2 : HasDerivAt (fun t : ℝ => ((k₂ : ℂ) + (g t : ℂ)) * u t 0)
              ((g' : ℂ) * u (x 0) 0 + ((k₂ : ℂ) + (g (x 0) : ℂ)) * u' (x 0) 0) (x 0) :=
            hgC.mul (hu (x 0) 0)
          have htot := (hterm0.add hterm1).add hterm2
          refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · simp [w, pauli, dotProduct, Fin.sum_univ_two]
          · simp [w', pauli, dotProduct, Fin.sum_univ_two]
            ring
        · have hterm0 : HasDerivAt (fun t : ℝ => (-Complex.I) * u' t 0)
              ((-Complex.I) * u'' (x 0) 0) (x 0) := (hu' 0).const_mul (-Complex.I)
          have hterm1 : HasDerivAt (fun t : ℝ => ((k₁ : ℂ) + (f t : ℂ)) * (Complex.I * u t 0))
              ((f' : ℂ) * (Complex.I * u (x 0) 0) +
                ((k₁ : ℂ) + (f (x 0) : ℂ)) * (Complex.I * u' (x 0) 0)) (x 0) :=
            hfC.mul ((hu (x 0) 0).const_mul Complex.I)
          have hterm2 : HasDerivAt (fun t : ℝ => ((k₂ : ℂ) + (g t : ℂ)) * (-u t 1))
              ((g' : ℂ) * (-u (x 0) 1) + ((k₂ : ℂ) + (g (x 0) : ℂ)) * (-u' (x 0) 1)) (x 0) :=
            hgC.mul (hu (x 0) 1).neg
          have htot := (hterm0.add hterm1).add hterm2
          refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
          · simp [w, pauli, dotProduct, Fin.sum_univ_two]
          · simp [w', pauli, dotProduct, Fin.sum_univ_two]
            ring
      have hDψ_eq : spinCDirac α ψ = fun y => E y • w (y 0) := funext hDψ
      rw [hDψ_eq]
      have hpd0 : partialDeriv 0 (fun y => E y • w (y 0)) x = E x • w' := by
        ext a
        unfold partialDeriv
        have hd : HasDerivAt (fun t : ℝ => E x * w t a) (E x * w' a) (x 0) :=
          (hw_deriv a).const_mul (E x)
        have heq : (fun t : ℝ => (E (Function.update x 0 t) • w (Function.update x 0 t 0)) a) =
            fun t : ℝ => E x * w t a := by
          funext t; simp [E]
        rw [heq, hd.deriv]; rfl
      have hpd1 : partialDeriv 1 (fun y => E y • w (y 0)) x =
          (Complex.I * (k₁ : ℂ)) • (E x • w (x 0)) := by
        ext a
        unfold partialDeriv
        have harg : HasDerivAt (fun t : ℝ =>
            Complex.I * ((k₁ : ℂ) * (t : ℂ) + (k₂ : ℂ) * (x 2 : ℂ)))
            (Complex.I * (k₁ : ℂ)) (x 1) := by
          have h1 : HasDerivAt (fun t : ℝ =>
              Complex.I * (k₂ : ℂ) * (x 2 : ℂ) + (Complex.I * (k₁ : ℂ)) * (t : ℂ))
              (Complex.I * (k₁ : ℂ)) (x 1) := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := x 1)).const_mul
              (Complex.I * (k₁ : ℂ))).const_add (Complex.I * (k₂ : ℂ) * (x 2 : ℂ))
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
        have hd := (harg.cexp).mul_const (w (x 0) a)
        have heq : (fun t : ℝ => (E (Function.update x 1 t) • w (Function.update x 1 t 0)) a) =
            fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * (t : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) *
              w (x 0) a := by
          funext t; simp [E]
        rw [heq, hd.deriv]
        simp only [E, Pi.smul_apply, smul_eq_mul]
        ring
      have hpd2 : partialDeriv 2 (fun y => E y • w (y 0)) x =
          (Complex.I * (k₂ : ℂ)) • (E x • w (x 0)) := by
        ext a
        unfold partialDeriv
        have harg : HasDerivAt (fun t : ℝ =>
            Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (t : ℂ)))
            (Complex.I * (k₂ : ℂ)) (x 2) := by
          have h1 : HasDerivAt (fun t : ℝ =>
              Complex.I * (k₁ : ℂ) * (x 1 : ℂ) + (Complex.I * (k₂ : ℂ)) * (t : ℂ))
              (Complex.I * (k₂ : ℂ)) (x 2) := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := x 2)).const_mul
              (Complex.I * (k₂ : ℂ))).const_add (Complex.I * (k₁ : ℂ) * (x 1 : ℂ))
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
        have hd := (harg.cexp).mul_const (w (x 0) a)
        have heq : (fun t : ℝ => (E (Function.update x 2 t) • w (Function.update x 2 t 0)) a) =
            fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (t : ℂ))) *
              w (x 0) a := by
          funext t; simp [E]
        rw [heq, hd.deriv]
        simp only [E, Pi.smul_apply, smul_eq_mul]
        ring
      unfold spinCDirac
      rw [Fin.sum_univ_three, hpd0, hpd1, hpd2]
      ext a
      fin_cases a <;>
        (simp [w, w', A, α, E, pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
         ring_nf
         simp [Complex.I_sq]
         ring)
