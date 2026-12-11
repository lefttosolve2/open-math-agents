import OMAStatements.S_mo_30306

open OMA.S_mo_30306

namespace OMA.P_mo_30306

-- ============================================================================
-- Section 1: Euclidean Inner Product & Quadratic Chirp Phase Derivative
-- ============================================================================

private theorem dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp only [dot]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem normSq_pos {n : ℕ} {b : Fin n → ℝ} (hb : b ≠ 0) : 0 < normSq b := by
  have hex : ∃ i : Fin n, b i ≠ 0 := by
    by_contra h
    apply hb
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  simp only [normSq, dot]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (b j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private theorem dot_add_smul {n : ℕ} (u q b : Fin n → ℝ) (t : ℝ) :
    dot u (fun i => q i + t * b i) = dot u q + t * dot u b := by
  simp only [dot, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem hasDerivAt_dot_line {n : ℕ} (u q b : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => dot u (fun i => q i + t * b i)) (dot u b) 0 := by
  have heq : (fun t : ℝ => dot u (fun i => q i + t * b i)) =
      (fun t : ℝ => dot u q + t * dot u b) := funext (dot_add_smul u q b)
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dot u b)).const_add (dot u q)

private theorem hasDerivAt_chirpPhase_line {n : ℕ} (a b q : Fin n → ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ => chirpPhase a b (fun i => q i + t * b i)) (dot a q) 0 := by
  have hnb : normSq b ≠ 0 := ne_of_gt (normSq_pos hb)
  have ha : HasDerivAt (fun t : ℝ => dot a (fun i => q i + t * b i)) (dot a b) 0 :=
    hasDerivAt_dot_line a q b
  have hb_line : HasDerivAt (fun t : ℝ => dot b (fun i => q i + t * b i)) (normSq b) 0 := by
    simpa [normSq] using hasDerivAt_dot_line b q b
  have h0_eq : (fun i => q i + (0 : ℝ) * b i) = q := by ext i; simp
  have hprod : HasDerivAt
      (fun t : ℝ => dot a (fun i => q i + t * b i) * dot b (fun i => q i + t * b i))
      (dot a b * dot b q + dot a q * normSq b) 0 := by
    simpa [h0_eq] using ha.fun_mul hb_line
  have hterm1 : HasDerivAt
      (fun t : ℝ => dot a (fun i => q i + t * b i) * dot b (fun i => q i + t * b i) / normSq b)
      ((dot a b * dot b q + dot a q * normSq b) / normSq b) 0 :=
    hprod.div_const (normSq b)
  have hsq : HasDerivAt
      (fun t : ℝ => (dot b (fun i => q i + t * b i)) ^ 2)
      (2 * dot b q * normSq b) 0 := by
    have h := hb_line.fun_pow 2
    simp only [h0_eq, Nat.cast_ofNat] at h
    exact h.congr_deriv (by ring)
  have hterm2 : HasDerivAt
      (fun t : ℝ => dot a b * (dot b (fun i => q i + t * b i)) ^ 2 / (2 * (normSq b) ^ 2))
      (dot a b * (2 * dot b q * normSq b) / (2 * (normSq b) ^ 2)) 0 :=
    (hsq.const_mul (dot a b)).div_const (2 * (normSq b) ^ 2)
  have hdiff := hterm1.sub hterm2
  refine hdiff.congr_deriv ?_
  field_simp [hnb]
  ring

-- ============================================================================
-- Section 2: Part 1 — Chirp Gauge Unitary Conjugation
-- ============================================================================

private theorem part1_chirp_conjugation (n : ℕ) (a b : Fin n → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (q : Fin n → ℝ) (hb : b ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) :
    chirpUnitaryInv a b (chirpUnitary a b ψ) q = ψ q ∧
    chirpUnitary a b (chirpUnitaryInv a b ψ) q = ψ q ∧
    ‖chirpUnitary a b ψ q‖ = ‖ψ q‖ ∧
    phiOp a b ψ q = chirpUnitaryInv a b (dirMom b (chirpUnitary a b ψ)) q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [chirpUnitaryInv, chirpUnitary, ← mul_assoc, ← Complex.exp_add]
    have h0 : ((-(chirpPhase a b q) : ℝ) : ℂ) * Complex.I +
        ((chirpPhase a b q : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  · simp only [chirpUnitaryInv, chirpUnitary, ← mul_assoc, ← Complex.exp_add]
    have h0 : ((chirpPhase a b q : ℝ) : ℂ) * Complex.I +
        ((-(chirpPhase a b q) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  · simp only [chirpUnitary, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · have h0_eq : (fun i => q i + (0 : ℝ) * b i) = q := by ext i; simp
    have hθ : HasDerivAt
        (fun t : ℝ => ((chirpPhase a b (fun i => q i + t * b i) : ℝ) : ℂ) * Complex.I)
        (((dot a q : ℝ) : ℂ) * Complex.I) 0 :=
      (hasDerivAt_chirpPhase_line a b q hb).ofReal_comp.mul_const Complex.I
    have hexp : HasDerivAt
        (fun t : ℝ => Complex.exp (((chirpPhase a b (fun i => q i + t * b i) : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) * (((dot a q : ℝ) : ℂ) * Complex.I)) 0 := by
      simpa [h0_eq] using hθ.cexp
    have hψ : HasDerivAt (fun t : ℝ => ψ (fun i => q i + t * b i))
        (deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) 0 := hdiff.hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ => chirpUnitary a b ψ (fun i => q i + t * b i))
        (Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) * (((dot a q : ℝ) : ℂ) * Complex.I) * ψ q +
         Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) *
           deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) 0 := by
      simpa [chirpUnitary, h0_eq] using hexp.fun_mul hψ
    simp only [phiOp, dirMom, chirpUnitaryInv, hmul.deriv]
    have hcancel : Complex.exp (((-(chirpPhase a b q) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h0 : ((-(chirpPhase a b q) : ℝ) : ℂ) * Complex.I +
          ((chirpPhase a b q : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    have hI2 : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    calc ((dot a q : ℝ) : ℂ) * ψ q + -Complex.I * deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0
        = 1 * (((-Complex.I) * Complex.I) * (((dot a q : ℝ) : ℂ) * ψ q) +
            (-Complex.I) * deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) := by
          rw [hI2]; ring
      _ = (Complex.exp (((-(chirpPhase a b q) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I)) *
          (((-Complex.I) * Complex.I) * (((dot a q : ℝ) : ℂ) * ψ q) +
            (-Complex.I) * deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) := by
          rw [hcancel]
      _ = Complex.exp (((-(chirpPhase a b q) : ℝ) : ℂ) * Complex.I) *
          (-Complex.I * (Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) *
            (((dot a q : ℝ) : ℂ) * Complex.I) * ψ q +
            Complex.exp (((chirpPhase a b q : ℝ) : ℂ) * Complex.I) *
              deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0)) := by ring

-- ============================================================================
-- Section 3: Part 2 — Exact Generalized Eigenfunctions of φ
-- ============================================================================

private theorem part2_eigenfn (n : ℕ) (a b k q : Fin n → ℝ) (hb : b ≠ 0) :
    ‖eigenFn a b k q‖ = 1 ∧
    phiOp a b (eigenFn a b k) q = ((dot b k : ℝ) : ℂ) * eigenFn a b k q := by
  constructor
  · exact Complex.norm_exp_ofReal_mul_I _
  · have h0_eq : (fun i => q i + (0 : ℝ) * b i) = q := by ext i; simp
    have hphase : HasDerivAt
        (fun t : ℝ => dot k (fun i => q i + t * b i) - chirpPhase a b (fun i => q i + t * b i))
        (dot b k - dot a q) 0 := by
      have hk := hasDerivAt_dot_line k q b
      rw [dot_comm k b] at hk
      exact hk.sub (hasDerivAt_chirpPhase_line a b q hb)
    have hexp : HasDerivAt (fun t : ℝ => eigenFn a b k (fun i => q i + t * b i))
        (eigenFn a b k q * (((dot b k - dot a q : ℝ) : ℂ) * Complex.I)) 0 := by
      simpa [eigenFn, h0_eq] using (hphase.ofReal_comp.mul_const Complex.I).cexp
    simp only [phiOp, dirMom, hexp.deriv]
    have hI2 : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    push_cast
    calc ((dot a q : ℝ) : ℂ) * eigenFn a b k q +
          -Complex.I * (eigenFn a b k q * ((((dot b k : ℝ) : ℂ) - ((dot a q : ℝ) : ℂ)) * Complex.I))
        = ((dot a q : ℝ) : ℂ) * eigenFn a b k q +
          ((-Complex.I) * Complex.I) * ((((dot b k : ℝ) : ℂ) - ((dot a q : ℝ) : ℂ)) * eigenFn a b k q) := by
          ring
      _ = ((dot b k : ℝ) : ℂ) * eigenFn a b k q := by rw [hI2]; ring

-- ============================================================================
-- Section 4: Part 3 — Spectral Family Axioms & Unitary Functional Calculus
-- ============================================================================

private theorem part3_spectral_family (n : ℕ) (v : Fin n → ℝ) (x y : ℝ)
    (ψ₁ ψ₂ : (Fin n → ℝ) → ℂ) (k : Fin n → ℝ) (p₁ p₂ : ℝ → ℝ) :
    specProj v x (specProj v y ψ₁) k = specProj v (min x y) ψ₁ k ∧
    starRingEnd ℂ (ψ₁ k) * specProj v x ψ₂ k =
      starRingEnd ℂ (specProj v x ψ₁ k) * ψ₂ k ∧
    ‖Complex.exp (((p₁ (dot v k) : ℝ) : ℂ) * Complex.I) * ψ₁ k‖ = ‖ψ₁ k‖ ∧
    Complex.exp ((((p₁ (dot v k) + p₂ (dot v k)) : ℝ) : ℂ) * Complex.I) * ψ₁ k =
      Complex.exp (((p₁ (dot v k) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((p₂ (dot v k) : ℝ) : ℂ) * Complex.I) * ψ₁ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [specProj, lt_min_iff]
    by_cases hx : dot v k < x <;> by_cases hy : dot v k < y <;> simp [hx, hy]
  · simp only [specProj]
    by_cases hx : dot v k < x <;> simp [hx]
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

-- ============================================================================
-- Section 5: Part 4 — Riemann–Stieltjes Spectral Integral Identity
-- ============================================================================

private theorem part4_spectral_integral (R : ℝ) (ψ₁ ψ₂ : ℝ → ℂ)
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) :
    (∀ x : ℝ, HasDerivAt (spectralCDF R ψ₁ ψ₂) (starRingEnd ℂ (ψ₁ x) * ψ₂ x) x) ∧
    (∫ t in (-R)..R, ((t : ℝ) : ℂ) * (starRingEnd ℂ (ψ₁ t) * ψ₂ t)) =
      ((R : ℝ) : ℂ) * spectralCDF R ψ₁ ψ₂ R - ∫ x in (-R)..R, spectralCDF R ψ₁ ψ₂ x := by
  have hcont_prod : Continuous (fun t : ℝ => starRingEnd ℂ (ψ₁ t) * ψ₂ t) :=
    (Complex.continuous_conj.comp hψ₁).mul hψ₂
  have hderivF : ∀ x : ℝ, HasDerivAt (spectralCDF R ψ₁ ψ₂) (starRingEnd ℂ (ψ₁ x) * ψ₂ x) x := by
    intro x
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont_prod.intervalIntegrable (-R) x)
      (hcont_prod.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x))
      hcont_prod.continuousAt
  refine ⟨hderivF, ?_⟩
  have hcontF : Continuous (spectralCDF R ψ₁ ψ₂) :=
    continuous_iff_continuousAt.mpr fun x => (hderivF x).continuousAt
  have hG : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ) * spectralCDF R ψ₁ ψ₂ t)
        (spectralCDF R ψ₁ ψ₂ x + ((x : ℝ) : ℂ) * (starRingEnd ℂ (ψ₁ x) * ψ₂ x)) x := by
    intro x _
    have hid : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    simpa using hid.fun_mul (hderivF x)
  have hintF : IntervalIntegrable (spectralCDF R ψ₁ ψ₂) MeasureTheory.volume (-R) R :=
    hcontF.intervalIntegrable (-R) R
  have hint_tprod : IntervalIntegrable
      (fun t : ℝ => ((t : ℝ) : ℂ) * (starRingEnd ℂ (ψ₁ t) * ψ₂ t))
      MeasureTheory.volume (-R) R :=
    (Complex.continuous_ofReal.mul hcont_prod).intervalIntegrable (-R) R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hintF.add hint_tprod)
  have hF0 : spectralCDF R ψ₁ ψ₂ (-R) = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_add hintF hint_tprod, hF0, mul_zero, sub_zero] at hftc
  exact eq_sub_of_add_eq' hftc

end OMA.P_mo_30306

theorem OMA.solution : type_of% @OMA.S_mo_30306.main :=
  ⟨OMA.P_mo_30306.part1_chirp_conjugation,
   OMA.P_mo_30306.part2_eigenfn,
   OMA.P_mo_30306.part3_spectral_family,
   OMA.P_mo_30306.part4_spectral_integral⟩
