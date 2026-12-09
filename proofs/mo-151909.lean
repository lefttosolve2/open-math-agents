import OMAStatements.S_mo_151909
import Mathlib

/-!
# Disproof of MO 151909: the Szegő projection on `S³ × S³ ⊂ ℂ⁴` is not an integral operator

We refute the affirmative claim using the compact, connected, smooth, generic,
Levi-generating CR submanifold `M0 = S³ × S³ ⊂ ℂ⁴` of real codimension `k = 2 > 1`
and CR dimension `2 ≥ 1`, equipped with its induced Euclidean Riemannian surface
measure `σ0` and orthogonal Szegő projection `S0 : L²(M0, σ0) → H²(M0, σ0)`.

Key steps:
1. Verify `IsCompactGenericLeviCR` for `M0 = S³ × S³` via the global smooth CR fields
   `V1(z) = (z̄₁, -z̄₀, 0, 0)` and `V2(z) = (0, 0, z̄₃, -z̄₂)`.
2. Construct `σ0` from four stereographic charts, prove `IsEuclideanSurfaceMeasure`,
   and derive the Hopf coordinate integration formula.
3. Prove `V2` is divergence-free on `(M0, σ0)` and construct smooth bump functions
   `fAB a b z = z₀^a z₁^b χ(|z₂|²)` supported in `{|z₂|² ≤ 1/2}` with exact Szegő
   projection `S0(fAB a b) = c0 z₀^a z₁^b` (`c0 = ∫₀¹ χ > 0`).
4. If `S0` had an off-diagonal integral kernel `K` on `U_tgt = {|p₂|² > 3/4}`, testing
   against peaking polynomials `P_m(y) = ((1 + y₀ p̄₀,₀ + y₁ p̄₀,₁)/2)^m` and applying
   dominated convergence yields `c0 = 0`, contradicting `c0 > 0`.
-/

namespace MO151909Proof

open MeasureTheory OMA.S_mo_151909

/-- Defining map for `S³ × S³ ⊂ ℂ⁴`. -/
def rho0 (z : Fin 4 → ℂ) : Fin 2 → ℝ :=
  ![Complex.normSq (z 0) + Complex.normSq (z 1) - 1,
    Complex.normSq (z 2) + Complex.normSq (z 3) - 1]

abbrev M0 : Set (Fin 4 → ℂ) := submanifold rho0

lemma mem_M0_iff (z : Fin 4 → ℂ) :
    z ∈ M0 ↔
      Complex.normSq (z 0) + Complex.normSq (z 1) = 1 ∧
      Complex.normSq (z 2) + Complex.normSq (z 3) = 1 := by
  simp only [M0, submanifold, Set.mem_ofPred_eq, rho0, funext_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_eq_zero]

lemma contDiff_normSq_coord (j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => Complex.normSq (z j)) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (z j).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ j)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (z j).im) :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ j)
  have hEq : (fun z : Fin 4 → ℂ => Complex.normSq (z j)) =
      fun z => (z j).re * (z j).re + (z j).im * (z j).im := by
    ext z; simp [Complex.normSq_apply]
  rw [hEq]
  exact (h1.mul h1).add (h2.mul h2)

lemma contDiff_rho0 : ContDiff ℝ (⊤ : ℕ∞) rho0 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ =>
      Complex.normSq (z 0) + Complex.normSq (z 1) - 1)
    exact ((contDiff_normSq_coord 0).add (contDiff_normSq_coord 1)).sub contDiff_const
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ =>
      Complex.normSq (z 2) + Complex.normSq (z 3) - 1)
    exact ((contDiff_normSq_coord 2).add (contDiff_normSq_coord 3)).sub contDiff_const

/-- Explicit real differential of `z ↦ normSq (z j)` at `p`. -/
noncomputable def dNormSqCoord (j : Fin 4) (p : Fin 4 → ℂ) : (Fin 4 → ℂ) →L[ℝ] ℝ :=
  (2 * (p j).re) • (Complex.reCLM.comp (ContinuousLinearMap.proj j)) +
  (2 * (p j).im) • (Complex.imCLM.comp (ContinuousLinearMap.proj j))

lemma hasFDerivAt_normSq_coord (j : Fin 4) (p : Fin 4 → ℂ) :
    HasFDerivAt (fun z : Fin 4 → ℂ => Complex.normSq (z j)) (dNormSqCoord j p) p := by
  have hre : HasFDerivAt (fun z : Fin 4 → ℂ => (z j).re)
      (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)).hasFDerivAt
  have him : HasFDerivAt (fun z : Fin 4 → ℂ => (z j).im)
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)).hasFDerivAt
  have hEq : (fun z : Fin 4 → ℂ => Complex.normSq (z j)) =
      ((fun z : Fin 4 → ℂ => (z j).re) * (fun z : Fin 4 → ℂ => (z j).re)) +
      ((fun z : Fin 4 → ℂ => (z j).im) * (fun z : Fin 4 → ℂ => (z j).im)) := by
    ext z; simp [Complex.normSq_apply]
  rw [hEq]
  have h := (hre.mul hre).add (him.mul him)
  suffices hD : fderiv ℝ (((fun z : Fin 4 → ℂ => (z j).re) * (fun z : Fin 4 → ℂ => (z j).re)) +
      ((fun z : Fin 4 → ℂ => (z j).im) * (fun z : Fin 4 → ℂ => (z j).im))) p =
      dNormSqCoord j p by
    rw [← hD]
    exact h.differentiableAt.hasFDerivAt
  rw [h.fderiv]
  ext w
  simp [dNormSqCoord]
  ring

lemma fderiv_rho0_apply (p v : Fin 4 → ℂ) :
    fderiv ℝ rho0 p v =
      ![2 * ((p 0).re * (v 0).re + (p 0).im * (v 0).im +
             (p 1).re * (v 1).re + (p 1).im * (v 1).im),
        2 * ((p 2).re * (v 2).re + (p 2).im * (v 2).im +
             (p 3).re * (v 3).re + (p 3).im * (v 3).im)] := by
  have h0 : HasFDerivAt (fun z : Fin 4 → ℂ => rho0 z 0)
      (dNormSqCoord 0 p + dNormSqCoord 1 p) p := by
    have h := ((hasFDerivAt_normSq_coord 0 p).add (hasFDerivAt_normSq_coord 1 p)).sub_const (1 : ℝ)
    exact h
  have h1 : HasFDerivAt (fun z : Fin 4 → ℂ => rho0 z 1)
      (dNormSqCoord 2 p + dNormSqCoord 3 p) p := by
    have h := ((hasFDerivAt_normSq_coord 2 p).add (hasFDerivAt_normSq_coord 3 p)).sub_const (1 : ℝ)
    exact h
  have hpi : HasFDerivAt rho0
      (ContinuousLinearMap.pi ![dNormSqCoord 0 p + dNormSqCoord 1 p,
        dNormSqCoord 2 p + dNormSqCoord 3 p]) p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
  rw [hpi.fderiv]
  ext i; fin_cases i <;> simp [dNormSqCoord] <;> ring

lemma isTangent_rho0_iff (p v : Fin 4 → ℂ) :
    IsTangent rho0 p v ↔
      ((p 0).re * (v 0).re + (p 0).im * (v 0).im +
       (p 1).re * (v 1).re + (p 1).im * (v 1).im = 0) ∧
      ((p 2).re * (v 2).re + (p 2).im * (v 2).im +
       (p 3).re * (v 3).re + (p 3).im * (v 3).im = 0) := by
  simp only [IsTangent, fderiv_rho0_apply, funext_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or]

lemma isCRTangent_rho0_iff (p v : Fin 4 → ℂ) :
    IsCRTangent rho0 p v ↔
      starRingEnd ℂ (p 0) * v 0 + starRingEnd ℂ (p 1) * v 1 = 0 ∧
      starRingEnd ℂ (p 2) * v 2 + starRingEnd ℂ (p 3) * v 3 = 0 := by
  simp only [IsCRTangent, isTangent_rho0_iff, Pi.smul_apply, smul_eq_mul,
    Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Global Hopf map `ℝ⁶ → S³ × S³ ⊂ ℂ⁴`. -/
noncomputable def hopf6 (u : Fin 6 → ℝ) : Fin 4 → ℂ :=
  ![(Real.cos (u 0) : ℂ) * Complex.exp (Complex.I * (u 1 : ℂ)),
    (Real.sin (u 0) : ℂ) * Complex.exp (Complex.I * (u 2 : ℂ)),
    (Real.cos (u 3) : ℂ) * Complex.exp (Complex.I * (u 4 : ℂ)),
    (Real.sin (u 3) : ℂ) * Complex.exp (Complex.I * (u 5 : ℂ))]

lemma normSq_exp_I_mul (t : ℝ) : Complex.normSq (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have h : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma hopf6_mem_M0 (u : Fin 6 → ℝ) : hopf6 u ∈ M0 := by
  rw [mem_M0_iff]
  simp only [hopf6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_mul, Complex.normSq_ofReal, normSq_exp_I_mul, mul_one]
  exact ⟨by simpa [sq] using Real.cos_sq_add_sin_sq (u 0),
         by simpa [sq] using Real.cos_sq_add_sin_sq (u 3)⟩

lemma hopf6_surj (z : Fin 4 → ℂ) (hz : z ∈ M0) : ∃ u : Fin 6 → ℝ, hopf6 u = z := by
  rw [mem_M0_iff] at hz
  have hS3 : ∀ w0 w1 : ℂ, Complex.normSq w0 + Complex.normSq w1 = 1 →
      ∃ r t1 t2 : ℝ,
        (Real.cos r : ℂ) * Complex.exp (Complex.I * (t1 : ℂ)) = w0 ∧
        (Real.sin r : ℂ) * Complex.exp (Complex.I * (t2 : ℂ)) = w1 := by
    intro w0 w1 hw
    have h0le : ‖w0‖ ≤ 1 := by
      have : ‖w0‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq]; linarith [Complex.normSq_nonneg w1]
      nlinarith [norm_nonneg w0]
    refine ⟨Real.arccos ‖w0‖, Complex.arg w0, Complex.arg w1, ?_, ?_⟩
    · rw [Real.cos_arccos (by linarith [norm_nonneg w0]) h0le, mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I w0
    · have hsin : Real.sin (Real.arccos ‖w0‖) = ‖w1‖ := by
        rw [Real.sin_arccos]
        have hsq : 1 - ‖w0‖ ^ 2 = ‖w1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
        rw [hsq, Real.sqrt_sq (norm_nonneg w1)]
      rw [hsin, mul_comm Complex.I]
      exact Complex.norm_mul_exp_arg_mul_I w1
  obtain ⟨r1, t1, t2, h10, h11⟩ := hS3 (z 0) (z 1) hz.1
  obtain ⟨r2, t3, t4, h20, h21⟩ := hS3 (z 2) (z 3) hz.2
  refine ⟨![r1, t1, t2, r2, t3, t4], ?_⟩
  ext i; fin_cases i
  · exact h10
  · exact h11
  · exact h20
  · exact h21

lemma continuous_hopf6 : Continuous hopf6 := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_apply 0))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply 1))))
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_apply 0))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply 2))))
  · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_apply 3))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply 4))))
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_apply 3))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply 5))))

/-- Global smooth CR vector fields `V1`, `V2` on `S³ × S³ ⊂ ℂ⁴` as `ℝ`-linear maps. -/
noncomputable def V1CLM : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi
    ![Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj 1),
      -(Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj 0)),
      0, 0]

noncomputable def V2CLM : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi
    ![0, 0,
      Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj 3),
      -(Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj 2))]

noncomputable def V1 (z : Fin 4 → ℂ) : Fin 4 → ℂ := V1CLM z
noncomputable def V2 (z : Fin 4 → ℂ) : Fin 4 → ℂ := V2CLM z

lemma V1_apply (z : Fin 4 → ℂ) :
    V1 z = ![starRingEnd ℂ (z 1), -starRingEnd ℂ (z 0), 0, 0] := by
  ext i; fin_cases i <;> simp [V1, V1CLM]

lemma V2_apply (z : Fin 4 → ℂ) :
    V2 z = ![0, 0, starRingEnd ℂ (z 3), -starRingEnd ℂ (z 2)] := by
  ext i; fin_cases i <;> simp [V2, V2CLM]

lemma isSmoothCRField_V1 : IsSmoothCRField rho0 V1 := by
  refine ⟨V1CLM.contDiff, fun p _ => ?_⟩
  rw [isCRTangent_rho0_iff, V1_apply]
  simp; ring

lemma isSmoothCRField_V2 : IsSmoothCRField rho0 V2 := by
  refine ⟨V2CLM.contDiff, fun p _ => ?_⟩
  rw [isCRTangent_rho0_iff, V2_apply]
  simp; ring

noncomputable def mulICLM : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin 4 → ℂ)).restrictScalars ℝ

lemma mulICLM_apply (v : Fin 4 → ℂ) : mulICLM v = Complex.I • v := rfl

lemma lieBracket_V1_IV1 (p : Fin 4 → ℂ) :
    lieBracket V1 (fun z => Complex.I • V1 z) p =
      ![-2 * Complex.I * p 0, -2 * Complex.I * p 1, 0, 0] := by
  have h1 : fderiv ℝ V1 p = V1CLM := V1CLM.hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fun z => Complex.I • V1 z) p = mulICLM.comp V1CLM :=
    (mulICLM.comp V1CLM).hasFDerivAt.fderiv
  simp only [lieBracket, h1, h2, ContinuousLinearMap.comp_apply, mulICLM_apply]
  change Complex.I • V1 (V1 p) - V1 (Complex.I • V1 p) = _
  ext i
  fin_cases i <;> simp [V1_apply] <;> ring

lemma lieBracket_V2_IV2 (p : Fin 4 → ℂ) :
    lieBracket V2 (fun z => Complex.I • V2 z) p =
      ![0, 0, -2 * Complex.I * p 2, -2 * Complex.I * p 3] := by
  have h1 : fderiv ℝ V2 p = V2CLM := V2CLM.hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fun z => Complex.I • V2 z) p = mulICLM.comp V2CLM :=
    (mulICLM.comp V2CLM).hasFDerivAt.fderiv
  simp only [lieBracket, h1, h2, ContinuousLinearMap.comp_apply, mulICLM_apply]
  change Complex.I • V2 (V2 p) - V2 (Complex.I • V2 p) = _
  ext i
  fin_cases i <;> simp [V2_apply] <;> ring

lemma isCompactGenericLeviCR_rho0 : IsCompactGenericLeviCR rho0 := by
  refine ⟨contDiff_rho0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨![1, 0, 1, 0], ?_⟩
    rw [mem_M0_iff]; simp
  · have hclosed : IsClosed M0 := isClosed_eq contDiff_rho0.continuous continuous_const
    have hsub : M0 ⊆ Metric.closedBall (0 : Fin 4 → ℂ) 1 := by
      intro z hz
      rw [mem_M0_iff] at hz
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      have hsq : ‖z j‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        fin_cases j
        · exact (by linarith [Complex.normSq_nonneg (z 1)] : Complex.normSq (z 0) ≤ 1)
        · exact (by linarith [Complex.normSq_nonneg (z 0)] : Complex.normSq (z 1) ≤ 1)
        · exact (by linarith [Complex.normSq_nonneg (z 3)] : Complex.normSq (z 2) ≤ 1)
        · exact (by linarith [Complex.normSq_nonneg (z 2)] : Complex.normSq (z 3) ≤ 1)
      nlinarith [norm_nonneg (z j)]
    exact (isCompact_closedBall (0 : Fin 4 → ℂ) 1).of_isClosed_subset hclosed hsub
  · change IsConnected M0
    have himg : M0 = hopf6 '' Set.univ := by
      ext z; constructor
      · intro hz; obtain ⟨u, rfl⟩ := hopf6_surj z hz; exact ⟨u, Set.mem_univ u, rfl⟩
      · rintro ⟨u, _, rfl⟩; exact hopf6_mem_M0 u
    rw [himg]
    exact isConnected_univ.image hopf6 continuous_hopf6.continuousOn
  · intro p hp y
    rw [mem_M0_iff] at hp
    refine ⟨![((y 0 / 2 : ℝ) : ℂ) * p 0, ((y 0 / 2 : ℝ) : ℂ) * p 1,
              ((y 1 / 2 : ℝ) : ℂ) * p 2, ((y 1 / 2 : ℝ) : ℂ) * p 3], ?_⟩
    rw [fderiv_rho0_apply]
    have hp1 : (p 0).re * (p 0).re + (p 0).im * (p 0).im +
        ((p 1).re * (p 1).re + (p 1).im * (p 1).im) = 1 := by
      simpa [Complex.normSq_apply] using hp.1
    have hp2 : (p 2).re * (p 2).re + (p 2).im * (p 2).im +
        ((p 3).re * (p 3).re + (p 3).im * (p 3).im) = 1 := by
      simpa [Complex.normSq_apply] using hp.2
    ext i; fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      linear_combination y 0 * hp1
    · dsimp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      linear_combination y 1 * hp2
  · intro p hp w
    rw [mem_M0_iff] at hp
    let a0 : ℝ := (p 0).re * (w 0).re + (p 0).im * (w 0).im +
      (p 1).re * (w 1).re + (p 1).im * (w 1).im
    let a1 : ℝ := (p 2).re * (w 2).re + (p 2).im * (w 2).im +
      (p 3).re * (w 3).re + (p 3).im * (w 3).im
    let v : Fin 4 → ℂ :=
      ![-(a0 : ℂ) * Complex.I * p 0, -(a0 : ℂ) * Complex.I * p 1,
        -(a1 : ℂ) * Complex.I * p 2, -(a1 : ℂ) * Complex.I * p 3]
    let u : Fin 4 → ℂ := w - Complex.I • v
    have hIv : Complex.I • v =
        ![(a0 : ℂ) * p 0, (a0 : ℂ) * p 1, (a1 : ℂ) * p 2, (a1 : ℂ) * p 3] := by
      have hIaux : ∀ (r : ℝ) (z : ℂ), Complex.I * (-(r : ℂ) * Complex.I * z) = (r : ℂ) * z := by
        intro r z
        calc Complex.I * (-(r : ℂ) * Complex.I * z)
            = -(r : ℂ) * (Complex.I * Complex.I) * z := by ring
          _ = (r : ℂ) * z := by rw [Complex.I_mul_I]; ring
      ext i; fin_cases i
      · exact hIaux a0 (p 0)
      · exact hIaux a0 (p 1)
      · exact hIaux a1 (p 2)
      · exact hIaux a1 (p 3)
    have hp1 : (p 0).re * (p 0).re + (p 0).im * (p 0).im +
        ((p 1).re * (p 1).re + (p 1).im * (p 1).im) = 1 := by
      simpa [Complex.normSq_apply] using hp.1
    have hp2 : (p 2).re * (p 2).re + (p 2).im * (p 2).im +
        ((p 3).re * (p 3).re + (p 3).im * (p 3).im) = 1 := by
      simpa [Complex.normSq_apply] using hp.2
    refine ⟨u, v, ?_, ?_, by simp [u]⟩
    · rw [isTangent_rho0_iff]
      simp only [u, hIv, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact ⟨by linear_combination -a0 * hp1, by linear_combination -a1 * hp2⟩
    · rw [isTangent_rho0_iff]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      exact ⟨by ring, by ring⟩
  · intro p hp w hw
    rw [mem_M0_iff] at hp
    rw [isTangent_rho0_iff] at hw
    let b0 : ℝ := -(1 / 2 : ℝ) *
      ((p 0).re * (w 0).im - (p 0).im * (w 0).re +
       (p 1).re * (w 1).im - (p 1).im * (w 1).re)
    let b1 : ℝ := -(1 / 2 : ℝ) *
      ((p 2).re * (w 2).im - (p 2).im * (w 2).re +
       (p 3).re * (w 3).im - (p 3).im * (w 3).re)
    let c : Fin 2 → ℝ := ![b0, b1]
    let Vs : Fin 2 → (Fin 4 → ℂ) → (Fin 4 → ℂ) := ![V1, V2]
    let s : Fin 4 → ℂ := ∑ j : Fin 2, c j • lieBracket (Vs j) (fun z => Complex.I • Vs j z) p
    let h : Fin 4 → ℂ := w - s
    have hs : s = ![(b0 : ℂ) * (-2 * Complex.I * p 0), (b0 : ℂ) * (-2 * Complex.I * p 1),
                    (b1 : ℂ) * (-2 * Complex.I * p 2), (b1 : ℂ) * (-2 * Complex.I * p 3)] := by
      simp only [s, Fin.sum_univ_two, c, Vs, Matrix.cons_val_zero, Matrix.cons_val_one,
        lieBracket_V1_IV1, lieBracket_V2_IV2]
      ext i; fin_cases i <;> simp [Complex.real_smul]
    have hconj1 : starRingEnd ℂ (p 0) * p 0 + starRingEnd ℂ (p 1) * p 1 = 1 := by
      rw [mul_comm _ (p 0), mul_comm _ (p 1), Complex.mul_conj, Complex.mul_conj,
        ← Complex.ofReal_add, hp.1, Complex.ofReal_one]
    have hconj2 : starRingEnd ℂ (p 2) * p 2 + starRingEnd ℂ (p 3) * p 3 = 1 := by
      rw [mul_comm _ (p 2), mul_comm _ (p 3), Complex.mul_conj, Complex.mul_conj,
        ← Complex.ofReal_add, hp.2, Complex.ofReal_one]
    have hre1 : (starRingEnd ℂ (p 0) * w 0 + starRingEnd ℂ (p 1) * w 1).re = 0 := by
      simp [Complex.add_re, Complex.mul_re]; linarith [hw.1]
    have hre2 : (starRingEnd ℂ (p 2) * w 2 + starRingEnd ℂ (p 3) * w 3).re = 0 := by
      simp [Complex.add_re, Complex.mul_re]; linarith [hw.2]
    have him1 : (starRingEnd ℂ (p 0) * w 0 + starRingEnd ℂ (p 1) * w 1).im = -2 * b0 := by
      simp only [b0, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have him2 : (starRingEnd ℂ (p 2) * w 2 + starRingEnd ℂ (p 3) * w 3).im = -2 * b1 := by
      simp only [b1, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    refine ⟨h, 2, c, Vs, ?_, ?_, by simp [h, s]⟩
    · rw [isCRTangent_rho0_iff]
      have hcalc1 : starRingEnd ℂ (p 0) * h 0 + starRingEnd ℂ (p 1) * h 1 =
          (starRingEnd ℂ (p 0) * w 0 + starRingEnd ℂ (p 1) * w 1) +
          2 * (b0 : ℂ) * Complex.I *
            (starRingEnd ℂ (p 0) * p 0 + starRingEnd ℂ (p 1) * p 1) := by
        simp only [h, hs, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hcalc2 : starRingEnd ℂ (p 2) * h 2 + starRingEnd ℂ (p 3) * h 3 =
          (starRingEnd ℂ (p 2) * w 2 + starRingEnd ℂ (p 3) * w 3) +
          2 * (b1 : ℂ) * Complex.I *
            (starRingEnd ℂ (p 2) * p 2 + starRingEnd ℂ (p 3) * p 3) := by
        simp only [h, hs, Pi.sub_apply, Matrix.cons_val]; ring
      rw [hcalc1, hcalc2, hconj1, hconj2, mul_one, mul_one]
      constructor
      · apply Complex.ext
        · simp [hre1]
        · simp [him1]
      · apply Complex.ext
        · simp [hre2]
        · simp [him2]
    · intro j; fin_cases j
      · exact isSmoothCRField_V1
      · exact isSmoothCRField_V2

/-! ### Module 2: Gram-matrix change of variables, stereographic charts, and `σ0` -/

lemma realInner_add_left {N : ℕ} (u1 u2 v : Fin N → ℂ) :
    realInner (u1 + u2) v = realInner u1 v + realInner u2 v := by
  simp only [realInner, Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma realInner_add_right {N : ℕ} (u v1 v2 : Fin N → ℂ) :
    realInner u (v1 + v2) = realInner u v1 + realInner u v2 := by
  simp only [realInner, Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma realInner_smul_left {N : ℕ} (c : ℝ) (u v : Fin N → ℂ) :
    realInner (c • u) v = c * realInner u v := by
  simp only [realInner, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma realInner_smul_right {N : ℕ} (c : ℝ) (u v : Fin N → ℂ) :
    realInner u (c • v) = c * realInner u v := by
  simp only [realInner, Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma realInner_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (u : ι → Fin N → ℂ)
    (v : Fin N → ℂ) :
    realInner (∑ a ∈ s, u a) v = ∑ a ∈ s, realInner (u a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, realInner_add_left, ih, Finset.sum_insert ha]

lemma realInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι) (u : Fin N → ℂ)
    (v : ι → Fin N → ℂ) :
    realInner u (∑ a ∈ s, v a) = ∑ a ∈ s, realInner u (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, realInner_add_right, ih, Finset.sum_insert ha]

lemma fderiv_single_eq_deriv_update {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin d) :
    fderiv ℝ Φ x (Pi.single i (1 : ℝ)) =
      deriv (fun t : ℝ => Φ (Function.update x i t)) (x i) := by
  have hg : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      have hEq : (fun t : ℝ => Function.update x j t j) = fun t => t := by
        ext t; simp
      rw [hEq, Pi.single_eq_same]
      exact hasDerivAt_id' (x j)
    · have hEq : (fun t : ℝ => Function.update x i t j) = fun _ => x j := by
        ext t; simp [Function.update_of_ne hji]
      rw [hEq, Pi.single_eq_of_ne hji]
      exact hasDerivAt_const (x i) (x j)
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ x) (Function.update x i (x i)) := by
    rw [hx]; exact hΦ.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => Φ (Function.update x i t))
      (fderiv ℝ Φ x (Pi.single i (1 : ℝ))) (x i) :=
    hΦ'.comp_hasDerivAt (x i) hg
  exact hcomp.deriv.symm

lemma gramMatrix_comp_det {N d : ℕ}
    (Ψ : (Fin d → ℝ) → (Fin N → ℂ)) (h : (Fin d → ℝ) → (Fin d → ℝ)) (u : Fin d → ℝ)
    (hΨ : DifferentiableAt ℝ Ψ (h u)) (hh : DifferentiableAt ℝ h u) :
    (gramMatrix (Ψ ∘ h) u).det =
      ((fderiv ℝ h u).det) ^ 2 * (gramMatrix Ψ (h u)).det := by
  let Lh : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (fderiv ℝ h u).toLinearMap
  let J : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' Lh
  have hG : gramMatrix (Ψ ∘ h) u = J.transpose * gramMatrix Ψ (h u) * J := by
    ext i j
    have hcomp : fderiv ℝ (Ψ ∘ h) u = (fderiv ℝ Ψ (h u)).comp (fderiv ℝ h u) :=
      fderiv_comp u hΨ hh
    have hexp : ∀ k : Fin d,
        fderiv ℝ (Ψ ∘ h) u (Pi.single k 1) =
          ∑ a : Fin d, J a k • fderiv ℝ Ψ (h u) (Pi.single a 1) := by
      intro k
      rw [hcomp, ContinuousLinearMap.comp_apply]
      have hvec : fderiv ℝ h u (Pi.single k 1) = ∑ a : Fin d, J a k • Pi.single a (1 : ℝ) := by
        ext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero]
        simp [J, Lh, LinearMap.toMatrix'_apply]
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun a _ => map_smul _ _ _
    simp only [gramMatrix, Matrix.of_apply, hexp, realInner_sum_left, realInner_sum_right,
      realInner_smul_left, realInner_smul_right, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hJ : J.det = (fderiv ℝ h u).det := by
    change (LinearMap.toMatrix' Lh).det = LinearMap.det Lh
    exact LinearMap.det_toMatrix' Lh
  rw [hJ]; ring

/-- 3D stereographic chart `ℝ³ → S³ ⊂ ℂ²` with sign `s ∈ {1, -1}`. -/
noncomputable def stereo1 (s : ℝ) (x : Fin 3 → ℝ) : Fin 2 → ℂ :=
  let D : ℝ := 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  ![⟨s * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / D, s * (2 * x 0) / D⟩,
    ⟨s * (2 * x 1) / D, s * (2 * x 2) / D⟩]

/-- Inverse of `stereo1 s` on `{z ∈ S³ | 1 + s * (z 0).re ≠ 0}`. -/
noncomputable def stereoInv1 (s : ℝ) (z : Fin 2 → ℂ) : Fin 3 → ℝ :=
  let d : ℝ := 1 + s * (z 0).re
  ![s * (z 0).im / d, s * (z 1).re / d, s * (z 1).im / d]

/-- 6D stereographic chart `ℝ⁶ → S³ × S³ ⊂ ℂ⁴`. -/
noncomputable def stereo6 (s1 s2 : ℝ) (x : Fin 6 → ℝ) : Fin 4 → ℂ :=
  let a := stereo1 s1 ![x 0, x 1, x 2]
  let b := stereo1 s2 ![x 3, x 4, x 5]
  ![a 0, a 1, b 0, b 1]

/-- Inverse of `stereo6 s1 s2`. -/
noncomputable def stereoInv6 (s1 s2 : ℝ) (z : Fin 4 → ℂ) : Fin 6 → ℝ :=
  let a := stereoInv1 s1 ![z 0, z 1]
  let b := stereoInv1 s2 ![z 2, z 3]
  ![a 0, a 1, a 2, b 0, b 1, b 2]

/-- Stereographic volume density `64 / (D₁³ D₂³)` on `ℝ⁶`. -/
noncomputable def stereoDens (x : Fin 6 → ℝ) : ℝ :=
  64 / ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 * (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) ^ 3)

lemma stereoDens_pos (x : Fin 6 → ℝ) : 0 < stereoDens x := by
  unfold stereoDens
  positivity

lemma stereo1_normSq {s : ℝ} (hs : s ^ 2 = 1) (x : Fin 3 → ℝ) :
    Complex.normSq (stereo1 s x 0) + Complex.normSq (stereo1 s x 1) = 1 := by
  have hD : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  simp only [stereo1, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_apply]
  field_simp [hD.ne']
  linear_combination ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2) * hs

lemma stereo6_mem_M0 {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (x : Fin 6 → ℝ) :
    stereo6 s1 s2 x ∈ M0 := by
  rw [mem_M0_iff]
  exact ⟨stereo1_normSq hs1 ![x 0, x 1, x 2], stereo1_normSq hs2 ![x 3, x 4, x 5]⟩

lemma stereoInv1_stereo1 {s : ℝ} (hs : s ^ 2 = 1) (x : Fin 3 → ℝ) :
    stereoInv1 s (stereo1 s x) = x := by
  have hD : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  have hd : 1 + s * (stereo1 s x 0).re = 2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    simp only [stereo1, Matrix.cons_val_zero]
    field_simp [hD.ne']
    linear_combination (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) * hs
  ext i; fin_cases i
  · dsimp only [Fin.zero_eta, stereoInv1, Matrix.cons_val_zero]
    rw [hd]; simp only [stereo1, Matrix.cons_val_zero]
    field_simp [hD.ne']; linear_combination x 0 * hs
  · dsimp only [Fin.mk_one, stereoInv1, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hd]; simp only [stereo1, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hD.ne']; linear_combination x 1 * hs
  · dsimp only [Fin.reduceFinMk, stereoInv1, Matrix.cons_val]
    rw [hd]; simp only [stereo1, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hD.ne']; linear_combination x 2 * hs

lemma stereo1_stereoInv1 {s : ℝ} (hs : s ^ 2 = 1) (z : Fin 2 → ℂ)
    (hz : Complex.normSq (z 0) + Complex.normSq (z 1) = 1)
    (hd : 1 + s * (z 0).re ≠ 0) :
    stereo1 s (stereoInv1 s z) = z := by
  have hz' : (z 0).re * (z 0).re + (z 0).im * (z 0).im +
      ((z 1).re * (z 1).re + (z 1).im * (z 1).im) = 1 := by
    simpa [Complex.normSq_apply] using hz
  have hD : 1 + (stereoInv1 s z 0) ^ 2 + (stereoInv1 s z 1) ^ 2 + (stereoInv1 s z 2) ^ 2 =
      2 / (1 + s * (z 0).re) := by
    simp only [stereoInv1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hd]
    linear_combination ((z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 + (z 0).re ^ 2) * hs + hz'
  have hnum : 1 - (stereoInv1 s z 0) ^ 2 - (stereoInv1 s z 1) ^ 2 - (stereoInv1 s z 2) ^ 2 =
      2 * s * (z 0).re / (1 + s * (z 0).re) := by
    simp only [stereoInv1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hd]
    linear_combination -((z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 + (z 0).re ^ 2) * hs - hz'
  ext i
  fin_cases i
  · apply Complex.ext
    · dsimp only [Fin.zero_eta, stereo1, Matrix.cons_val_zero]
      rw [hD, hnum]; field_simp [hd]; linear_combination (z 0).re * hs
    · dsimp only [Fin.zero_eta, stereo1, Matrix.cons_val_zero]
      rw [hD]; simp only [stereoInv1, Matrix.cons_val_zero]
      field_simp [hd]; linear_combination (z 0).im * hs
  · apply Complex.ext
    · dsimp only [Fin.mk_one, stereo1, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hD]; simp only [stereoInv1, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hd]; linear_combination (z 1).re * hs
    · dsimp only [Fin.mk_one, stereo1, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hD]; simp only [stereoInv1, Matrix.cons_val]
      field_simp [hd]; linear_combination (z 1).im * hs

lemma stereoInv6_stereo6 {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (x : Fin 6 → ℝ) :
    stereoInv6 s1 s2 (stereo6 s1 s2 x) = x := by
  have h1 := stereoInv1_stereo1 hs1 ![x 0, x 1, x 2]
  have h2 := stereoInv1_stereo1 hs2 ![x 3, x 4, x 5]
  have h1' : stereoInv1 s1 ![stereo6 s1 s2 x 0, stereo6 s1 s2 x 1] = ![x 0, x 1, x 2] := by
    convert h1 using 2; ext i; fin_cases i <;> rfl
  have h2' : stereoInv1 s2 ![stereo6 s1 s2 x 2, stereo6 s1 s2 x 3] = ![x 3, x 4, x 5] := by
    convert h2 using 2; ext i; fin_cases i <;> rfl
  ext i; fin_cases i <;>
    simp [stereoInv6, h1', h2']

lemma stereo6_stereoInv6 {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (z : Fin 4 → ℂ)
    (hz : z ∈ M0) (hd1 : 1 + s1 * (z 0).re ≠ 0) (hd2 : 1 + s2 * (z 2).re ≠ 0) :
    stereo6 s1 s2 (stereoInv6 s1 s2 z) = z := by
  rw [mem_M0_iff] at hz
  have h1 := stereo1_stereoInv1 hs1 ![z 0, z 1] hz.1 hd1
  have h2 := stereo1_stereoInv1 hs2 ![z 2, z 3] hz.2 hd2
  have h1' : stereo1 s1 ![stereoInv6 s1 s2 z 0, stereoInv6 s1 s2 z 1, stereoInv6 s1 s2 z 2] =
      ![z 0, z 1] := by
    convert h1 using 2; ext i; fin_cases i <;> rfl
  have h2' : stereo1 s2 ![stereoInv6 s1 s2 z 3, stereoInv6 s1 s2 z 4, stereoInv6 s1 s2 z 5] =
      ![z 2, z 3] := by
    convert h2 using 2; ext i; fin_cases i <;> rfl
  ext i; fin_cases i <;>
    simp [stereo6, h1', h2']

lemma contDiff_stereo6 (s1 s2 : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (stereo6 s1 s2) := by
  have hc : ∀ (f g : (Fin 6 → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 6 → ℝ => (⟨f x, g x⟩ : ℂ)) := by
    intro f g hf hg
    have hEq : (fun x : Fin 6 → ℝ => (⟨f x, g x⟩ : ℂ)) =
        fun x => (f x : ℂ) + Complex.I * (g x : ℂ) := by
      ext x; apply Complex.ext <;> simp
    rw [hEq]
    exact (Complex.ofRealCLM.contDiff.comp hf).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg))
  have hD1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 6 → ℝ => 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    fun_prop
  have hD2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 6 → ℝ => 1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) := by
    fun_prop
  have hD1_ne : ∀ x : Fin 6 → ℝ, 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := fun x => by positivity
  have hD2_ne : ∀ x : Fin 6 → ℝ, 1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≠ 0 := fun x => by positivity
  rw [contDiff_pi]
  intro i; fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 6 → ℝ =>
      (⟨s1 * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2),
        s1 * (2 * x 0) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)⟩ : ℂ))
    exact hc _ _ (ContDiff.div (by fun_prop) hD1 hD1_ne) (ContDiff.div (by fun_prop) hD1 hD1_ne)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 6 → ℝ =>
      (⟨s1 * (2 * x 1) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2),
        s1 * (2 * x 2) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)⟩ : ℂ))
    exact hc _ _ (ContDiff.div (by fun_prop) hD1 hD1_ne) (ContDiff.div (by fun_prop) hD1 hD1_ne)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 6 → ℝ =>
      (⟨s2 * (1 - x 3 ^ 2 - x 4 ^ 2 - x 5 ^ 2) / (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2),
        s2 * (2 * x 3) / (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)⟩ : ℂ))
    exact hc _ _ (ContDiff.div (by fun_prop) hD2 hD2_ne) (ContDiff.div (by fun_prop) hD2 hD2_ne)
  · change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 6 → ℝ =>
      (⟨s2 * (2 * x 4) / (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2),
        s2 * (2 * x 5) / (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)⟩ : ℂ))
    exact hc _ _ (ContDiff.div (by fun_prop) hD2 hD2_ne) (ContDiff.div (by fun_prop) hD2 hD2_ne)

lemma contDiffOn_stereoInv6 (s1 s2 : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stereoInv6 s1 s2)
      {z : Fin 4 → ℂ | 1 + s1 * (z 0).re ≠ 0 ∧ 1 + s2 * (z 2).re ≠ 0} := by
  have hre : ∀ j : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (z j).re) :=
    fun j => Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ j)
  have him : ∀ j : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (z j).im) :=
    fun j => Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ j)
  rw [contDiffOn_pi]
  intro i; fin_cases i
  · exact ContDiffOn.div ((contDiff_const.mul (him 0)).contDiffOn)
      ((contDiff_const.add (contDiff_const.mul (hre 0))).contDiffOn) (fun z hz => hz.1)
  · exact ContDiffOn.div ((contDiff_const.mul (hre 1)).contDiffOn)
      ((contDiff_const.add (contDiff_const.mul (hre 0))).contDiffOn) (fun z hz => hz.1)
  · exact ContDiffOn.div ((contDiff_const.mul (him 1)).contDiffOn)
      ((contDiff_const.add (contDiff_const.mul (hre 0))).contDiffOn) (fun z hz => hz.1)
  · exact ContDiffOn.div ((contDiff_const.mul (him 2)).contDiffOn)
      ((contDiff_const.add (contDiff_const.mul (hre 2))).contDiffOn) (fun z hz => hz.2)
  · exact ContDiffOn.div ((contDiff_const.mul (hre 3)).contDiffOn)
      ((contDiff_const.add (contDiff_const.mul (hre 2))).contDiffOn) (fun z hz => hz.2)
  · exact ContDiffOn.div ((contDiff_const.mul (him 3)).contDiffOn)
      ((contDiff_const.add (contDiff_const.mul (hre 2))).contDiffOn) (fun z hz => hz.2)

/-- Helper: rewrite the derivative value of a `HasDerivAt` along an equality. -/
lemma hasDerivAt_eq_deriv {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

/-- Helper: compute real derivative of `t ↦ ⟨f t, g t⟩ : ℂ`. -/
lemma hasDerivAt_complex_mk {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => (⟨f r, g r⟩ : ℂ)) ⟨f', g'⟩ t := by
  have hEq : (fun r => (⟨f r, g r⟩ : ℂ)) = fun r => f r • (1 : ℂ) + g r • Complex.I := by
    ext r; apply Complex.ext <;> simp
  have hEq' : (⟨f', g'⟩ : ℂ) = f' • (1 : ℂ) + g' • Complex.I := by
    apply Complex.ext <;> simp
  rw [hEq, hEq']
  exact (hf.smul_const (1 : ℂ)).add (hg.smul_const Complex.I)

/-- Explicit partial derivatives of `stereo1 s` along each coordinate `k : Fin 3`. -/
noncomputable def dStereo1 (s : ℝ) (x : Fin 3 → ℝ) (k : Fin 3) : Fin 2 → ℂ :=
  let D : ℝ := 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  match k with
  | 0 => ![⟨-4 * s * x 0 / D ^ 2, 2 * s * (1 - x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / D ^ 2⟩,
           ⟨-4 * s * x 0 * x 1 / D ^ 2, -4 * s * x 0 * x 2 / D ^ 2⟩]
  | 1 => ![⟨-4 * s * x 1 / D ^ 2, -4 * s * x 0 * x 1 / D ^ 2⟩,
           ⟨2 * s * (1 + x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2) / D ^ 2, -4 * s * x 1 * x 2 / D ^ 2⟩]
  | 2 => ![⟨-4 * s * x 2 / D ^ 2, -4 * s * x 0 * x 2 / D ^ 2⟩,
           ⟨-4 * s * x 1 * x 2 / D ^ 2, 2 * s * (1 + x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2) / D ^ 2⟩]

lemma hasDerivAt_stereo1_update (s : ℝ) (x : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => stereo1 s (Function.update x k t)) (dStereo1 s x k) (x k) := by
  have hD : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
  rw [hasDerivAt_pi]
  intro j
  fin_cases k
  · -- k = 0
    have hD' : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + x 1 ^ 2 + x 2 ^ 2) (2 * x 0) (x 0) :=
      hasDerivAt_eq_deriv
        ((((hasDerivAt_const (x 0) (1 : ℝ)).add ((hasDerivAt_id' (x 0)).pow 2)).add
          (hasDerivAt_const (x 0) (x 1 ^ 2))).add (hasDerivAt_const (x 0) (x 2 ^ 2)))
        (by norm_num)
    fin_cases j
    · dsimp only [Fin.zero_eta, dStereo1, Matrix.cons_val_zero]
      change HasDerivAt (fun t : ℝ =>
        (⟨s * (1 - t ^ 2 - x 1 ^ 2 - x 2 ^ 2) / (1 + t ^ 2 + x 1 ^ 2 + x 2 ^ 2),
          s * (2 * t) / (1 + t ^ 2 + x 1 ^ 2 + x 2 ^ 2)⟩ : ℂ)) _ (x 0)
      apply hasDerivAt_complex_mk
      · have hn : HasDerivAt (fun t : ℝ => s * (1 - t ^ 2 - x 1 ^ 2 - x 2 ^ 2))
            (-2 * s * x 0) (x 0) :=
          hasDerivAt_eq_deriv
            (((((hasDerivAt_const (x 0) (1 : ℝ)).sub ((hasDerivAt_id' (x 0)).pow 2)).sub
              (hasDerivAt_const (x 0) (x 1 ^ 2))).sub
              (hasDerivAt_const (x 0) (x 2 ^ 2))).const_mul s)
            (by norm_num; ring)
        exact hasDerivAt_eq_deriv (hn.div hD' hD) (by field_simp [hD]; ring)
      · have hn : HasDerivAt (fun t : ℝ => s * (2 * t)) (2 * s) (x 0) :=
          hasDerivAt_eq_deriv (((hasDerivAt_id' (x 0)).const_mul 2).const_mul s) (by ring)
        exact hasDerivAt_eq_deriv (hn.div hD' hD) (by field_simp [hD]; ring)
    · dsimp only [Fin.zero_eta, Fin.mk_one, dStereo1, Matrix.cons_val_one, Matrix.cons_val_zero]
      change HasDerivAt (fun t : ℝ =>
        (⟨s * (2 * x 1) / (1 + t ^ 2 + x 1 ^ 2 + x 2 ^ 2),
          s * (2 * x 2) / (1 + t ^ 2 + x 1 ^ 2 + x 2 ^ 2)⟩ : ℂ)) _ (x 0)
      apply hasDerivAt_complex_mk
      · exact hasDerivAt_eq_deriv
          ((hasDerivAt_const (x 0) (s * (2 * x 1))).div hD' hD) (by field_simp [hD]; ring)
      · exact hasDerivAt_eq_deriv
          ((hasDerivAt_const (x 0) (s * (2 * x 2))).div hD' hD) (by field_simp [hD]; ring)
  · -- k = 1
    have hD' : HasDerivAt (fun t : ℝ => 1 + x 0 ^ 2 + t ^ 2 + x 2 ^ 2) (2 * x 1) (x 1) :=
      hasDerivAt_eq_deriv
        ((((hasDerivAt_const (x 1) (1 : ℝ)).add
          (hasDerivAt_const (x 1) (x 0 ^ 2))).add ((hasDerivAt_id' (x 1)).pow 2)).add
          (hasDerivAt_const (x 1) (x 2 ^ 2)))
        (by norm_num)
    fin_cases j
    · dsimp only [Fin.zero_eta, Fin.mk_one, dStereo1, Matrix.cons_val_zero]
      change HasDerivAt (fun t : ℝ =>
        (⟨s * (1 - x 0 ^ 2 - t ^ 2 - x 2 ^ 2) / (1 + x 0 ^ 2 + t ^ 2 + x 2 ^ 2),
          s * (2 * x 0) / (1 + x 0 ^ 2 + t ^ 2 + x 2 ^ 2)⟩ : ℂ)) _ (x 1)
      apply hasDerivAt_complex_mk
      · have hn : HasDerivAt (fun t : ℝ => s * (1 - x 0 ^ 2 - t ^ 2 - x 2 ^ 2))
            (-2 * s * x 1) (x 1) :=
          hasDerivAt_eq_deriv
            (((((hasDerivAt_const (x 1) (1 : ℝ)).sub
              (hasDerivAt_const (x 1) (x 0 ^ 2))).sub ((hasDerivAt_id' (x 1)).pow 2)).sub
              (hasDerivAt_const (x 1) (x 2 ^ 2))).const_mul s)
            (by norm_num; ring)
        exact hasDerivAt_eq_deriv (hn.div hD' hD) (by field_simp [hD]; ring)
      · exact hasDerivAt_eq_deriv
          ((hasDerivAt_const (x 1) (s * (2 * x 0))).div hD' hD) (by field_simp [hD]; ring)
    · dsimp only [Fin.mk_one, dStereo1, Matrix.cons_val_one, Matrix.cons_val_zero]
      change HasDerivAt (fun t : ℝ =>
        (⟨s * (2 * t) / (1 + x 0 ^ 2 + t ^ 2 + x 2 ^ 2),
          s * (2 * x 2) / (1 + x 0 ^ 2 + t ^ 2 + x 2 ^ 2)⟩ : ℂ)) _ (x 1)
      apply hasDerivAt_complex_mk
      · have hn : HasDerivAt (fun t : ℝ => s * (2 * t)) (2 * s) (x 1) :=
          hasDerivAt_eq_deriv (((hasDerivAt_id' (x 1)).const_mul 2).const_mul s) (by ring)
        exact hasDerivAt_eq_deriv (hn.div hD' hD) (by field_simp [hD]; ring)
      · exact hasDerivAt_eq_deriv
          ((hasDerivAt_const (x 1) (s * (2 * x 2))).div hD' hD) (by field_simp [hD]; ring)
  · -- k = 2
    have hD' : HasDerivAt (fun t : ℝ => 1 + x 0 ^ 2 + x 1 ^ 2 + t ^ 2) (2 * x 2) (x 2) :=
      hasDerivAt_eq_deriv
        ((((hasDerivAt_const (x 2) (1 : ℝ)).add
          (hasDerivAt_const (x 2) (x 0 ^ 2))).add (hasDerivAt_const (x 2) (x 1 ^ 2))).add
          ((hasDerivAt_id' (x 2)).pow 2))
        (by norm_num)
    fin_cases j
    · dsimp only [Fin.zero_eta, Fin.reduceFinMk, dStereo1, Matrix.cons_val_zero]
      change HasDerivAt (fun t : ℝ =>
        (⟨s * (1 - x 0 ^ 2 - x 1 ^ 2 - t ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2 + t ^ 2),
          s * (2 * x 0) / (1 + x 0 ^ 2 + x 1 ^ 2 + t ^ 2)⟩ : ℂ)) _ (x 2)
      apply hasDerivAt_complex_mk
      · have hn : HasDerivAt (fun t : ℝ => s * (1 - x 0 ^ 2 - x 1 ^ 2 - t ^ 2))
            (-2 * s * x 2) (x 2) :=
          hasDerivAt_eq_deriv
            (((((hasDerivAt_const (x 2) (1 : ℝ)).sub
              (hasDerivAt_const (x 2) (x 0 ^ 2))).sub (hasDerivAt_const (x 2) (x 1 ^ 2))).sub
              ((hasDerivAt_id' (x 2)).pow 2)).const_mul s)
            (by norm_num; ring)
        exact hasDerivAt_eq_deriv (hn.div hD' hD) (by field_simp [hD]; ring)
      · exact hasDerivAt_eq_deriv
          ((hasDerivAt_const (x 2) (s * (2 * x 0))).div hD' hD) (by field_simp [hD]; ring)
    · dsimp only [Fin.mk_one, Fin.reduceFinMk, dStereo1, Matrix.cons_val_one, Matrix.cons_val_zero]
      change HasDerivAt (fun t : ℝ =>
        (⟨s * (2 * x 1) / (1 + x 0 ^ 2 + x 1 ^ 2 + t ^ 2),
          s * (2 * t) / (1 + x 0 ^ 2 + x 1 ^ 2 + t ^ 2)⟩ : ℂ)) _ (x 2)
      apply hasDerivAt_complex_mk
      · exact hasDerivAt_eq_deriv
          ((hasDerivAt_const (x 2) (s * (2 * x 1))).div hD' hD) (by field_simp [hD]; ring)
      · have hn : HasDerivAt (fun t : ℝ => s * (2 * t)) (2 * s) (x 2) :=
          hasDerivAt_eq_deriv (((hasDerivAt_id' (x 2)).const_mul 2).const_mul s) (by ring)
        exact hasDerivAt_eq_deriv (hn.div hD' hD) (by field_simp [hD]; ring)

lemma realInner_dStereo1 {s : ℝ} (hs : s ^ 2 = 1) (x : Fin 3 → ℝ) (i j : Fin 3) :
    realInner (dStereo1 s x i) (dStereo1 s x j) =
      if i = j then 4 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 else 0 := by
  have hD : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, realInner, Fin.sum_univ_two,
      dStereo1, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq];
     field_simp [hD];
     first | linear_combination 4 * (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 * hs | ring)

lemma gramMatrix_stereo6_det {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    (x : Fin 6 → ℝ) :
    (gramMatrix (stereo6 s1 s2) x).det = (stereoDens x) ^ 2 := by
  have hdiff : DifferentiableAt ℝ (stereo6 s1 s2) x :=
    (contDiff_stereo6 s1 s2).differentiable (by simp) x
  let x1 : Fin 3 → ℝ := ![x 0, x 1, x 2]
  let x2 : Fin 3 → ℝ := ![x 3, x 4, x 5]
  have hupd0 : ∀ t, ![Function.update x 0 t 0, Function.update x 0 t 1, Function.update x 0 t 2] =
      Function.update x1 0 t := by intro t; ext k; fin_cases k <;> rfl
  have hupd1 : ∀ t, ![Function.update x 1 t 0, Function.update x 1 t 1, Function.update x 1 t 2] =
      Function.update x1 1 t := by intro t; ext k; fin_cases k <;> rfl
  have hupd2 : ∀ t, ![Function.update x 2 t 0, Function.update x 2 t 1, Function.update x 2 t 2] =
      Function.update x1 2 t := by intro t; ext k; fin_cases k <;> rfl
  have hupd3 : ∀ t, ![Function.update x 3 t 3, Function.update x 3 t 4, Function.update x 3 t 5] =
      Function.update x2 0 t := by intro t; ext k; fin_cases k <;> rfl
  have hupd4 : ∀ t, ![Function.update x 4 t 3, Function.update x 4 t 4, Function.update x 4 t 5] =
      Function.update x2 1 t := by intro t; ext k; fin_cases k <;> rfl
  have hupd5 : ∀ t, ![Function.update x 5 t 3, Function.update x 5 t 4, Function.update x 5 t 5] =
      Function.update x2 2 t := by intro t; ext k; fin_cases k <;> rfl
  have hpartial : ∀ i : Fin 6, fderiv ℝ (stereo6 s1 s2) x (Pi.single i 1) =
      match i with
      | 0 => ![dStereo1 s1 x1 0 0, dStereo1 s1 x1 0 1, 0, 0]
      | 1 => ![dStereo1 s1 x1 1 0, dStereo1 s1 x1 1 1, 0, 0]
      | 2 => ![dStereo1 s1 x1 2 0, dStereo1 s1 x1 2 1, 0, 0]
      | 3 => ![0, 0, dStereo1 s2 x2 0 0, dStereo1 s2 x2 0 1]
      | 4 => ![0, 0, dStereo1 s2 x2 1 0, dStereo1 s2 x2 1 1]
      | 5 => ![0, 0, dStereo1 s2 x2 2 0, dStereo1 s2 x2 2 1] := by
    intro i
    rw [fderiv_single_eq_deriv_update hdiff i]
    apply HasDerivAt.deriv
    rw [hasDerivAt_pi]
    intro j
    fin_cases i
    · have hd := hasDerivAt_pi.mp (hasDerivAt_stereo1_update s1 x1 0)
      fin_cases j
      · dsimp only [Fin.zero_eta, stereo6, Matrix.cons_val_zero]
        rw [show (fun t => stereo1 s1 ![Function.update x 0 t 0, Function.update x 0 t 1,
            Function.update x 0 t 2] 0) = (fun t => stereo1 s1 (Function.update x1 0 t) 0) from
          funext fun t => congrArg (fun v => stereo1 s1 v 0) (hupd0 t)]
        exact hd 0
      · dsimp only [Fin.zero_eta, Fin.mk_one, stereo6, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show (fun t => stereo1 s1 ![Function.update x 0 t 0, Function.update x 0 t 1,
            Function.update x 0 t 2] 1) = (fun t => stereo1 s1 (Function.update x1 0 t) 1) from
          funext fun t => congrArg (fun v => stereo1 s1 v 1) (hupd0 t)]
        exact hd 1
      · dsimp only [Fin.zero_eta, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 0) (stereo1 s2 x2 0)
      · dsimp only [Fin.zero_eta, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 0) (stereo1 s2 x2 1)
    · have hd := hasDerivAt_pi.mp (hasDerivAt_stereo1_update s1 x1 1)
      fin_cases j
      · dsimp only [Fin.zero_eta, Fin.mk_one, stereo6, Matrix.cons_val_zero]
        rw [show (fun t => stereo1 s1 ![Function.update x 1 t 0, Function.update x 1 t 1,
            Function.update x 1 t 2] 0) = (fun t => stereo1 s1 (Function.update x1 1 t) 0) from
          funext fun t => congrArg (fun v => stereo1 s1 v 0) (hupd1 t)]
        exact hd 0
      · dsimp only [Fin.mk_one, stereo6, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show (fun t => stereo1 s1 ![Function.update x 1 t 0, Function.update x 1 t 1,
            Function.update x 1 t 2] 1) = (fun t => stereo1 s1 (Function.update x1 1 t) 1) from
          funext fun t => congrArg (fun v => stereo1 s1 v 1) (hupd1 t)]
        exact hd 1
      · dsimp only [Fin.mk_one, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 1) (stereo1 s2 x2 0)
      · dsimp only [Fin.mk_one, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 1) (stereo1 s2 x2 1)
    · have hd := hasDerivAt_pi.mp (hasDerivAt_stereo1_update s1 x1 2)
      fin_cases j
      · dsimp only [Fin.zero_eta, Fin.reduceFinMk, stereo6, Matrix.cons_val_zero]
        rw [show (fun t => stereo1 s1 ![Function.update x 2 t 0, Function.update x 2 t 1,
            Function.update x 2 t 2] 0) = (fun t => stereo1 s1 (Function.update x1 2 t) 0) from
          funext fun t => congrArg (fun v => stereo1 s1 v 0) (hupd2 t)]
        exact hd 0
      · dsimp only [Fin.mk_one, Fin.reduceFinMk, stereo6, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show (fun t => stereo1 s1 ![Function.update x 2 t 0, Function.update x 2 t 1,
            Function.update x 2 t 2] 1) = (fun t => stereo1 s1 (Function.update x1 2 t) 1) from
          funext fun t => congrArg (fun v => stereo1 s1 v 1) (hupd2 t)]
        exact hd 1
      · dsimp only [Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 2) (stereo1 s2 x2 0)
      · dsimp only [Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 2) (stereo1 s2 x2 1)
    · have hd := hasDerivAt_pi.mp (hasDerivAt_stereo1_update s2 x2 0)
      fin_cases j
      · dsimp only [Fin.zero_eta, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 3) (stereo1 s1 x1 0)
      · dsimp only [Fin.mk_one, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 3) (stereo1 s1 x1 1)
      · dsimp only [Fin.reduceFinMk]
        change HasDerivAt (fun t => stereo1 s2
          ![Function.update x 3 t 3, Function.update x 3 t 4, Function.update x 3 t 5] 0)
          (dStereo1 s2 x2 0 0) (x2 0)
        rw [show (fun t => stereo1 s2 ![Function.update x 3 t 3, Function.update x 3 t 4,
            Function.update x 3 t 5] 0) = (fun t => stereo1 s2 (Function.update x2 0 t) 0) from
          funext fun t => congrArg (fun v => stereo1 s2 v 0) (hupd3 t)]
        exact hd 0
      · dsimp only [Fin.reduceFinMk]
        change HasDerivAt (fun t => stereo1 s2
          ![Function.update x 3 t 3, Function.update x 3 t 4, Function.update x 3 t 5] 1)
          (dStereo1 s2 x2 0 1) (x2 0)
        rw [show (fun t => stereo1 s2 ![Function.update x 3 t 3, Function.update x 3 t 4,
            Function.update x 3 t 5] 1) = (fun t => stereo1 s2 (Function.update x2 0 t) 1) from
          funext fun t => congrArg (fun v => stereo1 s2 v 1) (hupd3 t)]
        exact hd 1
    · have hd := hasDerivAt_pi.mp (hasDerivAt_stereo1_update s2 x2 1)
      fin_cases j
      · dsimp only [Fin.zero_eta, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 4) (stereo1 s1 x1 0)
      · dsimp only [Fin.mk_one, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 4) (stereo1 s1 x1 1)
      · dsimp only [Fin.reduceFinMk]
        change HasDerivAt (fun t => stereo1 s2
          ![Function.update x 4 t 3, Function.update x 4 t 4, Function.update x 4 t 5] 0)
          (dStereo1 s2 x2 1 0) (x2 1)
        rw [show (fun t => stereo1 s2 ![Function.update x 4 t 3, Function.update x 4 t 4,
            Function.update x 4 t 5] 0) = (fun t => stereo1 s2 (Function.update x2 1 t) 0) from
          funext fun t => congrArg (fun v => stereo1 s2 v 0) (hupd4 t)]
        exact hd 0
      · dsimp only [Fin.reduceFinMk]
        change HasDerivAt (fun t => stereo1 s2
          ![Function.update x 4 t 3, Function.update x 4 t 4, Function.update x 4 t 5] 1)
          (dStereo1 s2 x2 1 1) (x2 1)
        rw [show (fun t => stereo1 s2 ![Function.update x 4 t 3, Function.update x 4 t 4,
            Function.update x 4 t 5] 1) = (fun t => stereo1 s2 (Function.update x2 1 t) 1) from
          funext fun t => congrArg (fun v => stereo1 s2 v 1) (hupd4 t)]
        exact hd 1
    · have hd := hasDerivAt_pi.mp (hasDerivAt_stereo1_update s2 x2 2)
      fin_cases j
      · dsimp only [Fin.zero_eta, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 5) (stereo1 s1 x1 0)
      · dsimp only [Fin.mk_one, Fin.reduceFinMk]
        simpa [stereo6] using hasDerivAt_const (x 5) (stereo1 s1 x1 1)
      · dsimp only [Fin.reduceFinMk]
        change HasDerivAt (fun t => stereo1 s2
          ![Function.update x 5 t 3, Function.update x 5 t 4, Function.update x 5 t 5] 0)
          (dStereo1 s2 x2 2 0) (x2 2)
        rw [show (fun t => stereo1 s2 ![Function.update x 5 t 3, Function.update x 5 t 4,
            Function.update x 5 t 5] 0) = (fun t => stereo1 s2 (Function.update x2 2 t) 0) from
          funext fun t => congrArg (fun v => stereo1 s2 v 0) (hupd5 t)]
        exact hd 0
      · dsimp only [Fin.reduceFinMk]
        change HasDerivAt (fun t => stereo1 s2
          ![Function.update x 5 t 3, Function.update x 5 t 4, Function.update x 5 t 5] 1)
          (dStereo1 s2 x2 2 1) (x2 2)
        rw [show (fun t => stereo1 s2 ![Function.update x 5 t 3, Function.update x 5 t 4,
            Function.update x 5 t 5] 1) = (fun t => stereo1 s2 (Function.update x2 2 t) 1) from
          funext fun t => congrArg (fun v => stereo1 s2 v 1) (hupd5 t)]
        exact hd 1
  let D1 : ℝ := 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  let D2 : ℝ := 1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2
  have hri1 : ∀ a b : Fin 3,
      realInner ![dStereo1 s1 x1 a 0, dStereo1 s1 x1 a 1, 0, 0]
                ![dStereo1 s1 x1 b 0, dStereo1 s1 x1 b 1, 0, 0] =
        if a = b then 4 / D1 ^ 2 else 0 := by
    intro a b
    have h := realInner_dStereo1 hs1 x1 a b
    simpa [realInner, Fin.sum_univ_four, Fin.sum_univ_two, D1, x1] using h
  have hri2 : ∀ a b : Fin 3,
      realInner ![0, 0, dStereo1 s2 x2 a 0, dStereo1 s2 x2 a 1]
                ![0, 0, dStereo1 s2 x2 b 0, dStereo1 s2 x2 b 1] =
        if a = b then 4 / D2 ^ 2 else 0 := by
    intro a b
    have h := realInner_dStereo1 hs2 x2 a b
    simpa [realInner, Fin.sum_univ_four, Fin.sum_univ_two, D2, x2] using h
  have hmat : gramMatrix (stereo6 s1 s2) x =
      Matrix.diagonal ![4 / D1 ^ 2, 4 / D1 ^ 2, 4 / D1 ^ 2,
                        4 / D2 ^ 2, 4 / D2 ^ 2, 4 / D2 ^ 2] := by
    ext i j
    simp only [gramMatrix, Matrix.of_apply, hpartial]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.diagonal_apply] <;>
      first
      | (rw [hri1]; simp)
      | (rw [hri2]; simp)
      | (simp [realInner, Fin.sum_univ_four])
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_six]
  have hD1 : D1 ≠ 0 := by dsimp only [D1]; positivity
  have hD2 : D2 ≠ 0 := by dsimp only [D2]; positivity
  change (4 / D1 ^ 2) * (4 / D1 ^ 2) * (4 / D1 ^ 2) *
      (4 / D2 ^ 2) * (4 / D2 ^ 2) * (4 / D2 ^ 2) = (64 / (D1 ^ 3 * D2 ^ 3)) ^ 2
  field_simp [hD1, hD2]
  ring

/-! ### Module 2B: Surface Measure `σ0`, Chart Invariance, and Hopf Integral Formula -/

lemma volume_coord_eq_zero (i : Fin 6) (c : ℝ) :
    MeasureTheory.volume {x : Fin 6 → ℝ | x i = c} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  have he := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  have hpre : {x : Fin 6 → ℝ | x i = c} = e ⁻¹' ({c} ×ˢ Set.univ) := by
    ext x
    simp [e]
  rw [hpre, he.measure_preimage
    ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_singleton, zero_mul]

lemma lintegral_prod_inv_one_add_sq_lt_top :
    ∀ n : ℕ, (∫⁻ x : Fin n → ℝ, ∏ i : Fin n,
      ENNReal.ofReal ((1 + (x i) ^ 2)⁻¹) ∂MeasureTheory.volume) < ⊤
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.lintegral_one]
    have hvol : MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      change MeasureTheory.Measure.pi (fun _ : Fin 0 => MeasureTheory.volume) Set.univ = 1
      rw [MeasureTheory.Measure.pi_univ]
      simp
    rw [hvol]
    exact ENNReal.one_lt_top
  | n + 1 => by
    let f : ℝ → ENNReal := fun t => ENNReal.ofReal ((1 + t ^ 2)⁻¹)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hcomp := he.lintegral_comp_emb e.symm.measurableEmbedding
      (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f (x i))
    rw [← hcomp]
    have hsplit : (fun p : ℝ × (Fin n → ℝ) => ∏ i : Fin (n + 1), f (e.symm p i)) =
        fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ j : Fin n, f (p.2 j) := by
      ext p
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hsplit, MeasureTheory.Measure.volume_eq_prod]
    have hf_meas : Measurable f :=
      ENNReal.measurable_ofReal.comp
        ((continuous_const.add (continuous_pow 2)).inv₀ (fun t => by dsimp; positivity)).measurable
    have hg_meas : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, f (y j)) :=
      Finset.measurable_prod _ fun j _ => hf_meas.comp (measurable_pi_apply j)
    rw [MeasureTheory.lintegral_prod_mul hf_meas.aemeasurable hg_meas.aemeasurable]
    have h1 : (∫⁻ t : ℝ, f t ∂MeasureTheory.volume) < ⊤ := by
      have hfin := integrable_inv_one_add_sq.hasFiniteIntegral
      have heq : (fun t : ℝ => f t) = fun t : ℝ => ‖(1 + t ^ 2)⁻¹‖ₑ := by
        ext t
        exact (Real.enorm_eq_ofReal (by positivity)).symm
      rw [heq]
      exact hfin
    exact ENNReal.mul_lt_top h1 (lintegral_prod_inv_one_add_sq_lt_top n)

lemma lintegral_stereoDens_lt_top :
    (∫⁻ x : Fin 6 → ℝ, ENNReal.ofReal (stereoDens x) ∂MeasureTheory.volume) < ⊤ := by
  have h3 : ∀ a b c : ℝ,
      (1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2) ≤ (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by
    intro a b c
    have ha : 1 + a ^ 2 ≤ 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
      nlinarith [sq_nonneg b, sq_nonneg c]
    have hb : 1 + b ^ 2 ≤ 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg c]
    have hc : 1 + c ^ 2 ≤ 1 + a ^ 2 + b ^ 2 + c ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg b]
    have h12 : (1 + a ^ 2) * (1 + b ^ 2) ≤
        (1 + a ^ 2 + b ^ 2 + c ^ 2) * (1 + a ^ 2 + b ^ 2 + c ^ 2) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hc (by positivity) (by positivity)
    have hcube : (1 + a ^ 2 + b ^ 2 + c ^ 2) * (1 + a ^ 2 + b ^ 2 + c ^ 2) *
        (1 + a ^ 2 + b ^ 2 + c ^ 2) = (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by ring
    linarith
  have hle : ∀ x : Fin 6 → ℝ,
      ENNReal.ofReal (stereoDens x) ≤
        (64 : ENNReal) * ∏ i : Fin 6, ENNReal.ofReal ((1 + (x i) ^ 2)⁻¹) := by
    intro x
    have hreal : stereoDens x ≤ 64 * ∏ i : Fin 6, (1 + (x i) ^ 2)⁻¹ := by
      unfold stereoDens
      rw [Fin.prod_univ_six]
      have h1 := h3 (x 0) (x 1) (x 2)
      have h2 := h3 (x 3) (x 4) (x 5)
      have hprod : ((1 + x 0 ^ 2) * (1 + x 1 ^ 2) * (1 + x 2 ^ 2)) *
          ((1 + x 3 ^ 2) * (1 + x 4 ^ 2) * (1 + x 5 ^ 2)) ≤
          (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 *
          (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) ^ 3 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hinv : ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 *
          (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) ^ 3)⁻¹ ≤
          (((1 + x 0 ^ 2) * (1 + x 1 ^ 2) * (1 + x 2 ^ 2)) *
          ((1 + x 3 ^ 2) * (1 + x 4 ^ 2) * (1 + x 5 ^ 2)))⁻¹ :=
        inv_anti₀ (by positivity) hprod
      have hmul : 64 / ((1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 *
          (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) ^ 3) ≤
          64 * (((1 + x 0 ^ 2) * (1 + x 1 ^ 2) * (1 + x 2 ^ 2)) *
          ((1 + x 3 ^ 2) * (1 + x 4 ^ 2) * (1 + x 5 ^ 2)))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by norm_num)
      have hrhs : (((1 + x 0 ^ 2) * (1 + x 1 ^ 2) * (1 + x 2 ^ 2)) *
          ((1 + x 3 ^ 2) * (1 + x 4 ^ 2) * (1 + x 5 ^ 2)))⁻¹ =
          (1 + x 0 ^ 2)⁻¹ * (1 + x 1 ^ 2)⁻¹ * (1 + x 2 ^ 2)⁻¹ *
          (1 + x 3 ^ 2)⁻¹ * (1 + x 4 ^ 2)⁻¹ * (1 + x 5 ^ 2)⁻¹ := by
        simp only [mul_inv_rev]
        ring
      linarith [hmul, hrhs]
    calc ENNReal.ofReal (stereoDens x)
        ≤ ENNReal.ofReal (64 * ∏ i : Fin 6, (1 + (x i) ^ 2)⁻¹) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal 64 * ENNReal.ofReal (∏ i : Fin 6, (1 + (x i) ^ 2)⁻¹) :=
          ENNReal.ofReal_mul (by norm_num)
      _ = (64 : ENNReal) * ∏ i : Fin 6, ENNReal.ofReal ((1 + (x i) ^ 2)⁻¹) := by
          rw [ENNReal.ofReal_ofNat,
            ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  calc (∫⁻ x : Fin 6 → ℝ, ENNReal.ofReal (stereoDens x) ∂MeasureTheory.volume)
      ≤ ∫⁻ x : Fin 6 → ℝ, (64 : ENNReal) *
          ∏ i : Fin 6, ENNReal.ofReal ((1 + (x i) ^ 2)⁻¹) ∂MeasureTheory.volume :=
        MeasureTheory.lintegral_mono hle
    _ = (64 : ENNReal) * ∫⁻ x : Fin 6 → ℝ,
          ∏ i : Fin 6, ENNReal.ofReal ((1 + (x i) ^ 2)⁻¹) ∂MeasureTheory.volume :=
        MeasureTheory.lintegral_const_mul _
          (Finset.measurable_prod _ fun j _ =>
            (ENNReal.measurable_ofReal.comp
              ((continuous_const.add (continuous_pow 2)).inv₀
                (fun t => by dsimp; positivity)).measurable).comp (measurable_pi_apply j))
    _ < ⊤ := ENNReal.mul_lt_top (by norm_num) (lintegral_prod_inv_one_add_sq_lt_top 6)

lemma measurable_stereoDens : Measurable (fun x : Fin 6 → ℝ => ENNReal.ofReal (stereoDens x)) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  unfold stereoDens
  refine continuous_const.div ?_ (fun x => by positivity)
  have hc : ∀ i : Fin 6, Continuous (fun x : Fin 6 → ℝ => x i ^ 2) :=
    fun i => (continuous_apply i).pow 2
  exact (((continuous_const.add (hc 0)).add (hc 1)).add (hc 2)).pow 3 |>.mul
    ((((continuous_const.add (hc 3)).add (hc 4)).add (hc 5)).pow 3)

/-- Stereographic chart valued in the subtype `M0`. -/
noncomputable def stereo6Sub (s1 s2 : ℝ) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    (x : Fin 6 → ℝ) : M0 :=
  ⟨stereo6 s1 s2 x, stereo6_mem_M0 hs1 hs2 x⟩

lemma continuous_stereo6Sub {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    Continuous (stereo6Sub s1 s2 hs1 hs2) :=
  (contDiff_stereo6 s1 s2).continuous.subtype_mk _

lemma measurable_stereoInv6 (s1 s2 : ℝ) : Measurable (stereoInv6 s1 s2) := by
  rw [measurable_pi_iff]
  intro i
  have hre : ∀ j : Fin 4, Measurable (fun z : Fin 4 → ℂ => (z j).re) :=
    fun j => Complex.continuous_re.measurable.comp (measurable_pi_apply j)
  have him : ∀ j : Fin 4, Measurable (fun z : Fin 4 → ℂ => (z j).im) :=
    fun j => Complex.continuous_im.measurable.comp (measurable_pi_apply j)
  fin_cases i
  · exact (measurable_const.mul (him 0)).div (measurable_const.add (measurable_const.mul (hre 0)))
  · exact (measurable_const.mul (hre 1)).div (measurable_const.add (measurable_const.mul (hre 0)))
  · exact (measurable_const.mul (him 1)).div (measurable_const.add (measurable_const.mul (hre 0)))
  · exact (measurable_const.mul (him 2)).div (measurable_const.add (measurable_const.mul (hre 2)))
  · exact (measurable_const.mul (hre 3)).div (measurable_const.add (measurable_const.mul (hre 2)))
  · exact (measurable_const.mul (him 3)).div (measurable_const.add (measurable_const.mul (hre 2)))

lemma measurableEmbedding_stereo6Sub {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    MeasurableEmbedding (stereo6Sub s1 s2 hs1 hs2) where
  injective := by
    intro x y hxy
    have hval : stereo6 s1 s2 x = stereo6 s1 s2 y := congrArg Subtype.val hxy
    calc x = stereoInv6 s1 s2 (stereo6 s1 s2 x) := (stereoInv6_stereo6 hs1 hs2 x).symm
      _ = stereoInv6 s1 s2 (stereo6 s1 s2 y) := by rw [hval]
      _ = y := stereoInv6_stereo6 hs1 hs2 y
  measurable := (continuous_stereo6Sub hs1 hs2).measurable
  measurableSet_image' := by
    intro s hs
    have himg : stereo6Sub s1 s2 hs1 hs2 '' s =
        {p : M0 | 1 + s1 * (p.1 0).re ≠ 0 ∧ 1 + s2 * (p.1 2).re ≠ 0} ∩
          (fun p : M0 => stereoInv6 s1 s2 p.1) ⁻¹' s := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hD : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
          have hd : 1 + s1 * (stereo6 s1 s2 x 0).re =
              2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
            change 1 + s1 * (s1 * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) /
              (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = _
            field_simp [hD.ne']
            linear_combination (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) * hs1
          change 1 + s1 * (stereo6 s1 s2 x 0).re ≠ 0
          rw [hd]; positivity
        · have hD : 0 < 1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 := by positivity
          have hd : 1 + s2 * (stereo6 s1 s2 x 2).re =
              2 / (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) := by
            change 1 + s2 * (s2 * (1 - x 3 ^ 2 - x 4 ^ 2 - x 5 ^ 2) /
              (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)) = _
            field_simp [hD.ne']
            linear_combination (1 - x 3 ^ 2 - x 4 ^ 2 - x 5 ^ 2) * hs2
          change 1 + s2 * (stereo6 s1 s2 x 2).re ≠ 0
          rw [hd]; positivity
        · change stereoInv6 s1 s2 (stereo6 s1 s2 x) ∈ s
          rw [stereoInv6_stereo6 hs1 hs2 x]
          exact hx
      · rintro ⟨⟨hd1, hd2⟩, hmem⟩
        refine ⟨stereoInv6 s1 s2 p.1, hmem, ?_⟩
        apply Subtype.ext
        exact stereo6_stereoInv6 hs1 hs2 p.1 p.2 hd1 hd2
    rw [himg]
    have hopen : IsOpen {p : M0 | 1 + s1 * (p.1 0).re ≠ 0 ∧ 1 + s2 * (p.1 2).re ≠ 0} :=
      (isOpen_ne.preimage (continuous_const.add (continuous_const.mul
        (Complex.continuous_re.comp ((continuous_apply 0).comp continuous_subtype_val))))).inter
      (isOpen_ne.preimage (continuous_const.add (continuous_const.mul
        (Complex.continuous_re.comp ((continuous_apply 2).comp continuous_subtype_val)))))
    exact hopen.measurableSet.inter
      (hs.preimage ((measurable_stereoInv6 s1 s2).comp measurable_subtype_coe))

/-- Pushforward measure from stereographic chart `(s1, s2)`. -/
noncomputable def stereoMeas (s1 s2 : ℝ) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    MeasureTheory.Measure M0 :=
  MeasureTheory.Measure.map (stereo6Sub s1 s2 hs1 hs2)
    (MeasureTheory.volume.withDensity fun x => ENNReal.ofReal (stereoDens x))

/-- The exact Euclidean surface measure `σ0` on `M0 = S³ × S³`. -/
noncomputable def σ0 : MeasureTheory.Measure M0 :=
  stereoMeas 1 1 (by norm_num) (by norm_num)

lemma isFiniteMeasure_stereoMeas {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    MeasureTheory.IsFiniteMeasure (stereoMeas s1 s2 hs1 hs2) := by
  refine ⟨?_⟩
  rw [stereoMeas, MeasureTheory.Measure.map_apply (continuous_stereo6Sub hs1 hs2).measurable
    MeasurableSet.univ, Set.preimage_univ,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
  exact lintegral_stereoDens_lt_top

instance : MeasureTheory.IsFiniteMeasure σ0 :=
  isFiniteMeasure_stereoMeas (by norm_num) (by norm_num)

/-- Master change-of-variables formula for smooth parametrizations into chart `(s1, s2)`. -/
lemma stereoMeas_image_eq_lintegral_gram
    {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    {U : Set (Fin 6 → ℝ)} (hU : IsOpen U)
    {Φ : (Fin 6 → ℝ) → (Fin 4 → ℂ)}
    (hΦ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    (hΦ_mem : ∀ u ∈ U, Φ u ∈ M0)
    (hΦ_inj : Set.InjOn Φ U)
    {E : Set (Fin 6 → ℝ)} (hE : MeasurableSet E) (hEU : E ⊆ U)
    (hEO : ∀ u ∈ E, 1 + s1 * (Φ u 0).re ≠ 0 ∧ 1 + s2 * (Φ u 2).re ≠ 0) :
    stereoMeas s1 s2 hs1 hs2 {p : M0 | p.1 ∈ Φ '' E} =
      ∫⁻ u in E, ENNReal.ofReal (Real.sqrt (gramMatrix Φ u).det) ∂MeasureTheory.volume := by
  let W : Set (Fin 6 → ℝ) :=
    U ∩ {u | 1 + s1 * (Φ u 0).re ≠ 0 ∧ 1 + s2 * (Φ u 2).re ≠ 0}
  have hW_open : IsOpen W := by
    have hΦ_cont : ContinuousOn Φ U := hΦ_diff.continuousOn
    have h1 : ContinuousOn (fun u => 1 + s1 * (Φ u 0).re) U :=
      continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn ((continuous_apply 0).comp_continuousOn hΦ_cont)))
    have h2 : ContinuousOn (fun u => 1 + s2 * (Φ u 2).re) U :=
      continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn ((continuous_apply 2).comp_continuousOn hΦ_cont)))
    have h12 : IsOpen (U ∩ {u | 1 + s1 * (Φ u 0).re ≠ 0}) :=
      h1.isOpen_inter_preimage hU isOpen_ne
    have h22 : IsOpen (U ∩ {u | 1 + s2 * (Φ u 2).re ≠ 0}) :=
      h2.isOpen_inter_preimage hU isOpen_ne
    have hEqW : W = (U ∩ {u | 1 + s1 * (Φ u 0).re ≠ 0}) ∩
        (U ∩ {u | 1 + s2 * (Φ u 2).re ≠ 0}) := by
      ext u; simp [W]; tauto
    rw [hEqW]
    exact h12.inter h22
  have hEW : E ⊆ W := fun u hu => ⟨hEU hu, hEO u hu⟩
  let h : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun u => stereoInv6 s1 s2 (Φ u)
  have h_comp : ∀ u ∈ W, stereo6 s1 s2 (h u) = Φ u :=
    fun u hu => stereo6_stereoInv6 hs1 hs2 (Φ u) (hΦ_mem u hu.1) hu.2.1 hu.2.2
  have h_injW : Set.InjOn h W := by
    intro u hu v hv huv
    apply hΦ_inj hu.1 hv.1
    rw [← h_comp u hu, ← h_comp v hv, huv]
  have h_contDiffW : ContDiffOn ℝ (⊤ : ℕ∞) h W :=
    (contDiffOn_stereoInv6 s1 s2).comp (hΦ_diff.mono Set.inter_subset_left) (fun u hu => hu.2)
  have h_fderiv : ∀ u ∈ E, HasFDerivWithinAt h (fderiv ℝ h u) E u := by
    intro u hu
    have hdiff : DifferentiableAt ℝ h u :=
      (h_contDiffW.differentiableOn (by simp)).differentiableAt (hW_open.mem_nhds (hEW hu))
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have h_img_meas : MeasurableSet (h '' E) :=
    hE.image_of_continuousOn_injOn (h_contDiffW.continuousOn.mono hEW) (h_injW.mono hEW)
  have h_set_eq : {p : M0 | p.1 ∈ Φ '' E} = stereo6Sub s1 s2 hs1 hs2 '' (h '' E) := by
    ext p
    constructor
    · rintro ⟨u, hu, hpu⟩
      refine ⟨h u, ⟨u, hu, rfl⟩, ?_⟩
      apply Subtype.ext
      change stereo6 s1 s2 (h u) = p.1
      rw [h_comp u (hEW hu), hpu]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (h_comp u (hEW hu)).symm⟩
  have h_pre : stereo6Sub s1 s2 hs1 hs2 ⁻¹' {p : M0 | p.1 ∈ Φ '' E} = h '' E := by
    rw [h_set_eq, Set.preimage_image_eq _ (measurableEmbedding_stereo6Sub hs1 hs2).injective]
  have h_meas_set : MeasurableSet {p : M0 | p.1 ∈ Φ '' E} := by
    rw [h_set_eq]
    exact (measurableEmbedding_stereo6Sub hs1 hs2).measurableSet_image.mpr h_img_meas
  rw [stereoMeas, MeasureTheory.Measure.map_apply (continuous_stereo6Sub hs1 hs2).measurable
    h_meas_set, h_pre, MeasureTheory.withDensity_apply _ h_img_meas]
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    MeasureTheory.volume hE h_fderiv (h_injW.mono hEW)]
  refine MeasureTheory.setLIntegral_congr_fun hE fun u hu => ?_
  have h_ev : stereo6 s1 s2 ∘ h =ᶠ[nhds u] Φ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW_open.mem_nhds (hEW hu), h_comp⟩
  have hG_eq : gramMatrix Φ u = gramMatrix (stereo6 s1 s2 ∘ h) u := by
    ext i j
    simp only [gramMatrix, Matrix.of_apply, h_ev.fderiv_eq]
  have hh_diff : DifferentiableAt ℝ h u :=
    (h_contDiffW.differentiableOn (by simp)).differentiableAt (hW_open.mem_nhds (hEW hu))
  have hs_diff : DifferentiableAt ℝ (stereo6 s1 s2) (h u) :=
    (contDiff_stereo6 s1 s2).differentiable (by simp) (h u)
  rw [hG_eq, gramMatrix_comp_det (stereo6 s1 s2) h u hs_diff hh_diff,
    gramMatrix_stereo6_det hs1 hs2 (h u)]
  have hsq : ((fderiv ℝ h u).det) ^ 2 * (stereoDens (h u)) ^ 2 =
      (|(fderiv ℝ h u).det| * stereoDens (h u)) ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [hsq, Real.sqrt_sq (mul_nonneg (abs_nonneg _) (stereoDens_pos _).le),
    ENNReal.ofReal_mul (abs_nonneg _)]

lemma measure_inter_eq_of_compl_zero {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) {A B : Set α} (hB : μ Bᶜ = 0) :
    μ (A ∩ B) = μ A := by
  have hle1 : μ (A ∩ B) ≤ μ A := MeasureTheory.measure_mono Set.inter_subset_left
  have hle2 : μ A ≤ μ (A ∩ B) := by
    calc μ A ≤ μ (A ∩ B ∪ Bᶜ) := MeasureTheory.measure_mono (fun x hx => by
          by_cases h : x ∈ B
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h)
      _ ≤ μ (A ∩ B) + μ Bᶜ := MeasureTheory.measure_union_le _ _
      _ = μ (A ∩ B) := by rw [hB, add_zero]
  exact le_antisymm hle1 hle2

/-- Boundary of any stereographic chart has `stereoMeas`-measure zero. -/
lemma stereoMeas_chart_compl_zero
    {s1 s2 t1 t2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    (ht1 : t1 ^ 2 = 1) (ht2 : t2 ^ 2 = 1) :
    stereoMeas s1 s2 hs1 hs2
      {p : M0 | ¬ (1 + t1 * (p.1 0).re ≠ 0 ∧ 1 + t2 * (p.1 2).re ≠ 0)} = 0 := by
  have hsub : {p : M0 | ¬ (1 + t1 * (p.1 0).re ≠ 0 ∧ 1 + t2 * (p.1 2).re ≠ 0)} =
      {p : M0 | 1 + t1 * (p.1 0).re = 0} ∪ {p : M0 | 1 + t2 * (p.1 2).re = 0} := by
    ext p; simp; tauto
  rw [hsub]
  refine MeasureTheory.measure_mono_null Set.Subset.rfl ?_
  rw [MeasureTheory.measure_union_null_iff]
  have hzero1 : stereoMeas s1 s2 hs1 hs2 {p : M0 | 1 + t1 * (p.1 0).re = 0} = 0 := by
    have hclosed : IsClosed {p : M0 | 1 + t1 * (p.1 0).re = 0} :=
      isClosed_eq (continuous_const.add (continuous_const.mul
        (Complex.continuous_re.comp ((continuous_apply 0).comp continuous_subtype_val))))
        continuous_const
    rw [stereoMeas, MeasureTheory.Measure.map_apply (continuous_stereo6Sub hs1 hs2).measurable
      hclosed.measurableSet]
    refine (MeasureTheory.withDensity_apply_eq_zero' measurable_stereoDens.aemeasurable).mpr ?_
    have hpre_sub : stereo6Sub s1 s2 hs1 hs2 ⁻¹' {p : M0 | 1 + t1 * (p.1 0).re = 0} ⊆
        {x : Fin 6 → ℝ | x 0 = 0} := by
      intro x hx
      change 1 + t1 * (s1 * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) /
        (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 0 at hx
      have hD : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
      have hnum : (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
          t1 * s1 * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) = 0 := by
        have hmul := congrArg (· * (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) hx
        rw [zero_mul] at hmul
        field_simp [hD.ne'] at hmul
        linarith
      have hts : t1 * s1 = 1 ∨ t1 * s1 = -1 := by
        have hsq : (t1 * s1) ^ 2 = 1 := by
          calc (t1 * s1) ^ 2 = t1 ^ 2 * s1 ^ 2 := mul_pow t1 s1 2
            _ = 1 * 1 := by rw [ht1, hs1]
            _ = 1 := one_mul 1
        exact sq_eq_one_iff.mp hsq
      rcases hts with h1 | h1
      · rw [h1, one_mul] at hnum; linarith
      · rw [h1] at hnum
        change x 0 = 0
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    exact MeasureTheory.measure_mono_null (Set.inter_subset_right.trans hpre_sub)
      (volume_coord_eq_zero 0 0)
  have hzero2 : stereoMeas s1 s2 hs1 hs2 {p : M0 | 1 + t2 * (p.1 2).re = 0} = 0 := by
    have hclosed : IsClosed {p : M0 | 1 + t2 * (p.1 2).re = 0} :=
      isClosed_eq (continuous_const.add (continuous_const.mul
        (Complex.continuous_re.comp ((continuous_apply 2).comp continuous_subtype_val))))
        continuous_const
    rw [stereoMeas, MeasureTheory.Measure.map_apply (continuous_stereo6Sub hs1 hs2).measurable
      hclosed.measurableSet]
    refine (MeasureTheory.withDensity_apply_eq_zero' measurable_stereoDens.aemeasurable).mpr ?_
    have hpre_sub : stereo6Sub s1 s2 hs1 hs2 ⁻¹' {p : M0 | 1 + t2 * (p.1 2).re = 0} ⊆
        {x : Fin 6 → ℝ | x 3 = 0} := by
      intro x hx
      change 1 + t2 * (s2 * (1 - x 3 ^ 2 - x 4 ^ 2 - x 5 ^ 2) /
        (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)) = 0 at hx
      have hD : 0 < 1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 := by positivity
      have hnum : (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) +
          t2 * s2 * (1 - x 3 ^ 2 - x 4 ^ 2 - x 5 ^ 2) = 0 := by
        have hmul := congrArg (· * (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2)) hx
        rw [zero_mul] at hmul
        field_simp [hD.ne'] at hmul
        linarith
      have hts : t2 * s2 = 1 ∨ t2 * s2 = -1 := by
        have hsq : (t2 * s2) ^ 2 = 1 := by
          calc (t2 * s2) ^ 2 = t2 ^ 2 * s2 ^ 2 := mul_pow t2 s2 2
            _ = 1 * 1 := by rw [ht2, hs2]
            _ = 1 := one_mul 1
        exact sq_eq_one_iff.mp hsq
      rcases hts with h1 | h1
      · rw [h1, one_mul] at hnum; linarith
      · rw [h1] at hnum
        change x 3 = 0
        nlinarith [sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5)]
    exact MeasureTheory.measure_mono_null (Set.inter_subset_right.trans hpre_sub)
      (volume_coord_eq_zero 3 0)
  exact ⟨hzero1, hzero2⟩

/-- All 4 stereographic pushforward measures agree with `σ0`. -/
lemma stereoMeas_eq_σ0 {s1 s2 : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) :
    stereoMeas s1 s2 hs1 hs2 = σ0 := by
  have h11 : (1 : ℝ) ^ 2 = 1 := by norm_num
  ext A hA
  let O1 : Set M0 := {p : M0 | 1 + (1 : ℝ) * (p.1 0).re ≠ 0 ∧ 1 + (1 : ℝ) * (p.1 2).re ≠ 0}
  let O2 : Set M0 := {p : M0 | 1 + s1 * (p.1 0).re ≠ 0 ∧ 1 + s2 * (p.1 2).re ≠ 0}
  have hO1_meas : MeasurableSet O1 :=
    ((isOpen_ne.preimage (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp ((continuous_apply 0).comp continuous_subtype_val))))).inter
     (isOpen_ne.preimage (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp ((continuous_apply 2).comp
        continuous_subtype_val)))))).measurableSet
  have hO2_meas : MeasurableSet O2 :=
    ((isOpen_ne.preimage (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp ((continuous_apply 0).comp continuous_subtype_val))))).inter
     (isOpen_ne.preimage (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp ((continuous_apply 2).comp
        continuous_subtype_val)))))).measurableSet
  have hnull_s : stereoMeas s1 s2 hs1 hs2 (O1 ∩ O2)ᶜ = 0 := by
    rw [Set.compl_inter]
    exact MeasureTheory.measure_union_null
      (stereoMeas_chart_compl_zero hs1 hs2 h11 h11)
      (stereoMeas_chart_compl_zero hs1 hs2 hs1 hs2)
  have hnull_0 : σ0 (O1 ∩ O2)ᶜ = 0 := by
    rw [Set.compl_inter]
    exact MeasureTheory.measure_union_null
      (stereoMeas_chart_compl_zero h11 h11 h11 h11)
      (stereoMeas_chart_compl_zero h11 h11 hs1 hs2)
  have hEq_s : stereoMeas s1 s2 hs1 hs2 A = stereoMeas s1 s2 hs1 hs2 (A ∩ (O1 ∩ O2)) :=
    (measure_inter_eq_of_compl_zero _ hnull_s).symm
  have hEq_0 : σ0 A = σ0 (A ∩ (O1 ∩ O2)) :=
    (measure_inter_eq_of_compl_zero _ hnull_0).symm
  rw [hEq_s, hEq_0]
  let E : Set (Fin 6 → ℝ) := stereo6Sub 1 1 h11 h11 ⁻¹' (A ∩ (O1 ∩ O2))
  have hE : MeasurableSet E :=
    (hA.inter (hO1_meas.inter hO2_meas)).preimage (continuous_stereo6Sub h11 h11).measurable
  have hset : A ∩ (O1 ∩ O2) = {p : M0 | p.1 ∈ stereo6 1 1 '' E} := by
    ext p
    constructor
    · rintro ⟨hpA, hp1, hp2⟩
      refine ⟨stereoInv6 1 1 p.1, ?_, stereo6_stereoInv6 h11 h11 p.1 p.2 hp1.1 hp1.2⟩
      change stereo6Sub 1 1 h11 h11 (stereoInv6 1 1 p.1) ∈ A ∩ (O1 ∩ O2)
      have heq : stereo6Sub 1 1 h11 h11 (stereoInv6 1 1 p.1) = p :=
        Subtype.ext (stereo6_stereoInv6 h11 h11 p.1 p.2 hp1.1 hp1.2)
      rw [heq]
      exact ⟨hpA, hp1, hp2⟩
    · rintro ⟨x, hx, hpx⟩
      have heq : stereo6Sub 1 1 h11 h11 x = p := Subtype.ext hpx
      rw [← heq]
      exact hx
  rw [hset]
  have h_inj : Set.InjOn (stereo6 1 1) Set.univ := fun x _ y _ hxy => by
    calc x = stereoInv6 1 1 (stereo6 1 1 x) := (stereoInv6_stereo6 h11 h11 x).symm
      _ = stereoInv6 1 1 (stereo6 1 1 y) := by rw [hxy]
      _ = y := stereoInv6_stereo6 h11 h11 y
  have hLHS := stereoMeas_image_eq_lintegral_gram hs1 hs2 isOpen_univ
    (contDiff_stereo6 1 1).contDiffOn (fun x _ => stereo6_mem_M0 h11 h11 x)
    h_inj hE (Set.subset_univ E) (fun x hx => hx.2.2)
  have hRHS := stereoMeas_image_eq_lintegral_gram h11 h11 isOpen_univ
    (contDiff_stereo6 1 1).contDiffOn (fun x _ => stereo6_mem_M0 h11 h11 x)
    h_inj hE (Set.subset_univ E) (fun x hx => hx.2.1)
  exact hLHS.trans hRHS.symm

/-- General surface measure formula for `σ0` (without requiring immersion). -/
lemma σ0_image_eq_lintegral_gram
    {U : Set (Fin 6 → ℝ)} (hU : IsOpen U)
    {Φ : (Fin 6 → ℝ) → (Fin 4 → ℂ)}
    (hΦ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    (hΦ_inj : Set.InjOn Φ U)
    (hΦ_mem : ∀ u ∈ U, Φ u ∈ M0)
    {E : Set (Fin 6 → ℝ)} (hE : MeasurableSet E) (hEU : E ⊆ U) :
    σ0 {p : M0 | p.1 ∈ Φ '' E} =
      ∫⁻ u in E, ENNReal.ofReal (Real.sqrt (gramMatrix Φ u).det) ∂MeasureTheory.volume := by
  have h11 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hΦ_meas : MeasurableSet (E ∩ {u | 1 + (Φ u 0).re ≠ 0}) := by
    have hcont : ContinuousOn (fun u => 1 + (Φ u 0).re) U :=
      continuousOn_const.add
        (Complex.continuous_re.comp_continuousOn
          ((continuous_apply 0).comp_continuousOn hΦ_diff.continuousOn))
    have ho : IsOpen (U ∩ {u | 1 + (Φ u 0).re ≠ 0}) :=
      hcont.isOpen_inter_preimage hU isOpen_ne
    have heq : E ∩ {u | 1 + (Φ u 0).re ≠ 0} = E ∩ (U ∩ {u | 1 + (Φ u 0).re ≠ 0}) := by
      ext u; constructor <;> rintro ⟨hu1, hu2⟩
      · exact ⟨hu1, hEU hu1, hu2⟩
      · exact ⟨hu1, hu2.2⟩
    rw [heq]; exact hE.inter ho.measurableSet
  have hΦ_meas2 : MeasurableSet (E ∩ {u | 1 + (Φ u 2).re ≠ 0}) := by
    have hcont : ContinuousOn (fun u => 1 + (Φ u 2).re) U :=
      continuousOn_const.add
        (Complex.continuous_re.comp_continuousOn
          ((continuous_apply 2).comp_continuousOn hΦ_diff.continuousOn))
    have ho : IsOpen (U ∩ {u | 1 + (Φ u 2).re ≠ 0}) :=
      hcont.isOpen_inter_preimage hU isOpen_ne
    have heq : E ∩ {u | 1 + (Φ u 2).re ≠ 0} = E ∩ (U ∩ {u | 1 + (Φ u 2).re ≠ 0}) := by
      ext u; constructor <;> rintro ⟨hu1, hu2⟩
      · exact ⟨hu1, hEU hu1, hu2⟩
      · exact ⟨hu1, hu2.2⟩
    rw [heq]; exact hE.inter ho.measurableSet
  let E1 : Set (Fin 6 → ℝ) := (E ∩ {u | 1 + (Φ u 0).re ≠ 0}) ∩ (E ∩ {u | 1 + (Φ u 2).re ≠ 0})
  let E2 : Set (Fin 6 → ℝ) := (E ∩ {u | 1 + (Φ u 0).re ≠ 0}) \ (E ∩ {u | 1 + (Φ u 2).re ≠ 0})
  let E3 : Set (Fin 6 → ℝ) := (E ∩ {u | 1 + (Φ u 2).re ≠ 0}) \ (E ∩ {u | 1 + (Φ u 0).re ≠ 0})
  let E4 : Set (Fin 6 → ℝ) := (E \ (E ∩ {u | 1 + (Φ u 0).re ≠ 0})) \ (E ∩ {u | 1 + (Φ u 2).re ≠ 0})
  have hE1 : MeasurableSet E1 := hΦ_meas.inter hΦ_meas2
  have hE2 : MeasurableSet E2 := hΦ_meas.diff hΦ_meas2
  have hE3 : MeasurableSet E3 := hΦ_meas2.diff hΦ_meas
  have hE4 : MeasurableSet E4 := (hE.diff hΦ_meas).diff hΦ_meas2
  have hpiece : ∀ (s1 s2 : ℝ) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (F : Set (Fin 6 → ℝ)),
      MeasurableSet F → F ⊆ U →
      (∀ u ∈ F, 1 + s1 * (Φ u 0).re ≠ 0 ∧ 1 + s2 * (Φ u 2).re ≠ 0) →
      σ0 {p : M0 | p.1 ∈ Φ '' F} =
        ∫⁻ u in F, ENNReal.ofReal (Real.sqrt (gramMatrix Φ u).det) ∂MeasureTheory.volume := by
    intro s1 s2 hs1 hs2 F hF hFU hFO
    rw [← stereoMeas_eq_σ0 hs1 hs2]
    exact stereoMeas_image_eq_lintegral_gram hs1 hs2 hU hΦ_diff hΦ_mem hΦ_inj hF hFU hFO
  have hm_img : ∀ (s1 s2 : ℝ) (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1) (F : Set (Fin 6 → ℝ)),
      MeasurableSet F → F ⊆ U →
      (∀ u ∈ F, 1 + s1 * (Φ u 0).re ≠ 0 ∧ 1 + s2 * (Φ u 2).re ≠ 0) →
      MeasurableSet {p : M0 | p.1 ∈ Φ '' F} := by
    intro s1 s2 hs1 hs2 F hF hFU hFO
    let h : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun u => stereoInv6 s1 s2 (Φ u)
    have hcont : ContinuousOn h F :=
      (contDiffOn_stereoInv6 s1 s2).continuousOn.comp (hΦ_diff.continuousOn.mono hFU)
        (fun u hu => hFO u hu)
    have hinj : Set.InjOn h F := fun u hu v hv huv => by
      apply hΦ_inj (hFU hu) (hFU hv)
      rw [← stereo6_stereoInv6 hs1 hs2 (Φ u) (hΦ_mem u (hFU hu)) (hFO u hu).1 (hFO u hu).2,
          ← stereo6_stereoInv6 hs1 hs2 (Φ v) (hΦ_mem v (hFU hv)) (hFO v hv).1 (hFO v hv).2]
      exact congrArg (stereo6 s1 s2) huv
    have hset : {p : M0 | p.1 ∈ Φ '' F} = stereo6Sub s1 s2 hs1 hs2 '' (h '' F) := by
      ext p; constructor
      · rintro ⟨u, hu, hpu⟩
        refine ⟨h u, ⟨u, hu, rfl⟩, Subtype.ext ?_⟩
        change stereo6 s1 s2 (h u) = p.1
        rw [stereo6_stereoInv6 hs1 hs2 (Φ u) (hΦ_mem u (hFU hu)) (hFO u hu).1 (hFO u hu).2, hpu]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, (stereo6_stereoInv6 hs1 hs2 (Φ u) (hΦ_mem u (hFU hu))
          (hFO u hu).1 (hFO u hu).2).symm⟩
    rw [hset]
    exact (measurableEmbedding_stereo6Sub hs1 hs2).measurableSet_image.mpr
      (hF.image_of_continuousOn_injOn hcont hinj)
  have hO1 : ∀ u ∈ E1, 1 + (1 : ℝ) * (Φ u 0).re ≠ 0 ∧ 1 + (1 : ℝ) * (Φ u 2).re ≠ 0 := by
    intro u hu; simp only [E1, Set.mem_inter_iff, Set.mem_ofPred_eq] at hu
    exact ⟨by rw [one_mul]; exact hu.1.2, by rw [one_mul]; exact hu.2.2⟩
  have hO2 : ∀ u ∈ E2, 1 + (1 : ℝ) * (Φ u 0).re ≠ 0 ∧ 1 + (-1 : ℝ) * (Φ u 2).re ≠ 0 := by
    intro u hu; simp only [E2, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq] at hu
    have h2 : 1 + (Φ u 2).re = 0 := by
      by_contra hne; exact hu.2 ⟨hu.1.1, hne⟩
    exact ⟨by rw [one_mul]; exact hu.1.2, by linarith⟩
  have hO3 : ∀ u ∈ E3, 1 + (-1 : ℝ) * (Φ u 0).re ≠ 0 ∧ 1 + (1 : ℝ) * (Φ u 2).re ≠ 0 := by
    intro u hu; simp only [E3, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq] at hu
    have h1 : 1 + (Φ u 0).re = 0 := by
      by_contra hne; exact hu.2 ⟨hu.1.1, hne⟩
    exact ⟨by linarith, by rw [one_mul]; exact hu.1.2⟩
  have hO4 : ∀ u ∈ E4, 1 + (-1 : ℝ) * (Φ u 0).re ≠ 0 ∧ 1 + (-1 : ℝ) * (Φ u 2).re ≠ 0 := by
    intro u hu; simp only [E4, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq] at hu
    have h1 : 1 + (Φ u 0).re = 0 := by
      by_contra hne; exact hu.1.2 ⟨hu.1.1, hne⟩
    have h2 : 1 + (Φ u 2).re = 0 := by
      by_contra hne; exact hu.2 ⟨hu.1.1, hne⟩
    exact ⟨by linarith, by linarith⟩
  have hE1U : E1 ⊆ U := fun u hu => hEU hu.1.1
  have hE2U : E2 ⊆ U := fun u hu => hEU hu.1.1
  have hE3U : E3 ⊆ U := fun u hu => hEU hu.1.1
  have hE4U : E4 ⊆ U := fun u hu => hEU hu.1.1
  have hpart : E = ((E1 ∪ E2) ∪ E3) ∪ E4 := by
    ext u; simp only [Set.mem_union, E1, E2, E3, E4, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq]
    by_cases h0 : 1 + (Φ u 0).re ≠ 0 <;> by_cases h2 : 1 + (Φ u 2).re ≠ 0 <;> tauto
  have hd12 : Disjoint E1 E2 := Set.disjoint_left.mpr fun u hu1 hu2 => hu2.2 hu1.2
  have hd123 : Disjoint (E1 ∪ E2) E3 := Set.disjoint_left.mpr fun u hu12 hu3 => by
    rcases hu12 with hu1 | hu2
    · exact hu3.2 hu1.1
    · exact hu3.2 hu2.1
  have hd1234 : Disjoint ((E1 ∪ E2) ∪ E3) E4 := Set.disjoint_left.mpr fun u hu123 hu4 => by
    rcases hu123 with (hu1 | hu2) | hu3
    · exact hu4.1.2 hu1.1
    · exact hu4.1.2 hu2.1
    · exact hu4.2 hu3.1
  have himg_disj : ∀ A B : Set (Fin 6 → ℝ), A ⊆ U → B ⊆ U → Disjoint A B →
      Disjoint {p : M0 | p.1 ∈ Φ '' A} {p : M0 | p.1 ∈ Φ '' B} := by
    intro A B hAU hBU hAB
    refine Set.disjoint_left.mpr fun p ⟨u, hu, hpu⟩ ⟨v, hv, hpv⟩ => ?_
    have huv : u = v := hΦ_inj (hAU hu) (hBU hv) (hpu.trans hpv.symm)
    subst huv
    exact Set.disjoint_left.mp hAB hu hv
  have himg_union : ∀ A B : Set (Fin 6 → ℝ),
      {p : M0 | p.1 ∈ Φ '' (A ∪ B)} = {p : M0 | p.1 ∈ Φ '' A} ∪ {p : M0 | p.1 ∈ Φ '' B} := by
    intro A B; ext p; simp [Set.image_union]
  have hm1' := hm_img 1 1 h11 h11 E1 hE1 hE1U hO1
  have hm2' := hm_img 1 (-1) h11 hm1 E2 hE2 hE2U hO2
  have hm3' := hm_img (-1) 1 hm1 h11 E3 hE3 hE3U hO3
  have hm4' := hm_img (-1) (-1) hm1 hm1 E4 hE4 hE4U hO4
  have hdisj1234 : Disjoint (({p : M0 | p.1 ∈ Φ '' E1} ∪ {p : M0 | p.1 ∈ Φ '' E2}) ∪
      {p : M0 | p.1 ∈ Φ '' E3}) {p : M0 | p.1 ∈ Φ '' E4} := by
    rw [← himg_union, ← himg_union]
    exact himg_disj _ _ (Set.union_subset (Set.union_subset hE1U hE2U) hE3U) hE4U hd1234
  have hdisj123 : Disjoint ({p : M0 | p.1 ∈ Φ '' E1} ∪ {p : M0 | p.1 ∈ Φ '' E2})
      {p : M0 | p.1 ∈ Φ '' E3} := by
    rw [← himg_union]
    exact himg_disj _ _ (Set.union_subset hE1U hE2U) hE3U hd123
  have hdisj12 := himg_disj _ _ hE1U hE2U hd12
  rw [hpart, himg_union, himg_union, himg_union,
      MeasureTheory.measure_union hdisj1234 hm4',
      MeasureTheory.measure_union hdisj123 hm3',
      MeasureTheory.measure_union hdisj12 hm2']
  rw [hpiece 1 1 h11 h11 E1 hE1 hE1U hO1,
      hpiece 1 (-1) h11 hm1 E2 hE2 hE2U hO2,
      hpiece (-1) 1 hm1 h11 E3 hE3 hE3U hO3,
      hpiece (-1) (-1) hm1 hm1 E4 hE4 hE4U hO4]
  rw [MeasureTheory.lintegral_union hE4 hd1234,
      MeasureTheory.lintegral_union hE3 hd123,
      MeasureTheory.lintegral_union hE2 hd12]

/-- `σ0` is the exact Euclidean surface measure on `M0 = S³ × S³`. -/
lemma isEuclideanSurfaceMeasure_σ0 : IsEuclideanSurfaceMeasure rho0 σ0 :=
  ⟨inferInstance, fun _ _ hU hΦ_diff hΦ_inj hΦ_mem _ _ hE hEU =>
    σ0_image_eq_lintegral_gram hU hΦ_diff hΦ_inj hΦ_mem hE hEU⟩

/-- Open Hopf coordinate box `(0, π/2) × (0, 2π)² × (0, π/2) × (0, 2π)²`. -/
def U_hopf : Set (Fin 6 → ℝ) :=
  {u | 0 < u 0 ∧ u 0 < Real.pi / 2 ∧
       0 < u 1 ∧ u 1 < 2 * Real.pi ∧
       0 < u 2 ∧ u 2 < 2 * Real.pi ∧
       0 < u 3 ∧ u 3 < Real.pi / 2 ∧
       0 < u 4 ∧ u 4 < 2 * Real.pi ∧
       0 < u 5 ∧ u 5 < 2 * Real.pi}

lemma isOpen_U_hopf : IsOpen U_hopf := by
  have hi : ∀ (k : Fin 6) (a b : ℝ), IsOpen {u : Fin 6 → ℝ | a < u k ∧ u k < b} :=
    fun k a b => (isOpen_lt continuous_const (continuous_apply k)).inter
      (isOpen_lt (continuous_apply k) continuous_const)
  have hEq : U_hopf =
      {u | 0 < u 0 ∧ u 0 < Real.pi / 2} ∩
      {u | 0 < u 1 ∧ u 1 < 2 * Real.pi} ∩
      {u | 0 < u 2 ∧ u 2 < 2 * Real.pi} ∩
      {u | 0 < u 3 ∧ u 3 < Real.pi / 2} ∩
      {u | 0 < u 4 ∧ u 4 < 2 * Real.pi} ∩
      {u | 0 < u 5 ∧ u 5 < 2 * Real.pi} := by
    ext u; simp [U_hopf]; tauto
  rw [hEq]
  exact (((((hi 0 _ _).inter (hi 1 _ _)).inter (hi 2 _ _)).inter
    (hi 3 _ _)).inter (hi 4 _ _)).inter (hi 5 _ _)

lemma contDiff_hopf6 : ContDiff ℝ (⊤ : ℕ∞) hopf6 := by
  rw [contDiff_pi]
  intro i
  have hcoord : ∀ j : Fin 6, ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 6 → ℝ => u j) :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) j).contDiff
  have hexp : ∀ j : Fin 6,
      ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 6 → ℝ => Complex.exp (Complex.I * (u j : ℂ))) := by
    intro j
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 6 → ℝ => Complex.I * (u j : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hcoord j))
    have hexpC : ContDiff ℂ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
    exact (hexpC.restrict_scalars ℝ).comp h1
  fin_cases i
  · exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hcoord 0))).mul (hexp 1)
  · exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (hcoord 0))).mul (hexp 2)
  · exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hcoord 3))).mul (hexp 4)
  · exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (hcoord 3))).mul (hexp 5)

lemma exp_I_inj_on_Ioo {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 2 * Real.pi)
    (hb0 : 0 < b) (hb1 : b < 2 * Real.pi)
    (h : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ))) :
    a = b := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hre : a = b + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, one_mul, mul_zero, add_zero, zero_add, mul_one] at him
    linarith
  have hk0 : k = 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt1 : (k : ℝ) < 1 := by nlinarith
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hklt : k < 1 := by exact_mod_cast hlt1
    have hkgt : -1 < k := by exact_mod_cast hgt1
    omega
  rw [hk0] at hre
  simp at hre
  exact hre

lemma injOn_hopf6 : Set.InjOn hopf6 U_hopf := by
  intro u hu v hv huv
  have hcoord : ∀ j : Fin 4, hopf6 u j = hopf6 v j := fun j => congrFun huv j
  have h0_eq : u 0 = v 0 := by
    have hn := congrArg (‖·‖) (hcoord 0)
    simp only [hopf6, Matrix.cons_val_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one] at hn
    rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2.1⟩),
        abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos], hv.2.1⟩)] at hn
    exact Real.injOn_cos ⟨hu.1.le, by linarith [hu.2.1, Real.pi_pos]⟩
      ⟨hv.1.le, by linarith [hv.2.1, Real.pi_pos]⟩ hn
  have h3_eq : u 3 = v 3 := by
    have hn := congrArg (‖·‖) (hcoord 2)
    simp only [hopf6, Matrix.cons_val, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one] at hn
    rw [abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.2.2.2.2.2.2.1, Real.pi_pos],
          hu.2.2.2.2.2.2.2.1⟩),
        abs_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.2.2.2.2.2.2.1, Real.pi_pos],
          hv.2.2.2.2.2.2.2.1⟩)] at hn
    exact Real.injOn_cos
      ⟨hu.2.2.2.2.2.2.1.le, by linarith [hu.2.2.2.2.2.2.2.1, Real.pi_pos]⟩
      ⟨hv.2.2.2.2.2.2.1.le, by linarith [hv.2.2.2.2.2.2.2.1, Real.pi_pos]⟩ hn
  have h1_eq : u 1 = v 1 := by
    have h0 := hcoord 0
    simp only [hopf6, Matrix.cons_val_zero, h0_eq] at h0
    have hc : (Real.cos (v 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos], hv.2.1⟩).ne'
    exact exp_I_inj_on_Ioo hu.2.2.1 hu.2.2.2.1 hv.2.2.1 hv.2.2.2.1 (mul_left_cancel₀ hc h0)
  have h2_eq : u 2 = v 2 := by
    have h1 := hcoord 1
    simp only [hopf6, Matrix.cons_val_one, Matrix.cons_val_zero, h0_eq] at h1
    have hs : (Real.sin (v 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (Real.sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2.1, Real.pi_pos])).ne'
    exact exp_I_inj_on_Ioo hu.2.2.2.2.1 hu.2.2.2.2.2.1
      hv.2.2.2.2.1 hv.2.2.2.2.2.1 (mul_left_cancel₀ hs h1)
  have h4_eq : u 4 = v 4 := by
    have h2 := hcoord 2
    simp only [hopf6, Matrix.cons_val, h3_eq] at h2
    have hc : (Real.cos (v 3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hv.2.2.2.2.2.2.1, Real.pi_pos], hv.2.2.2.2.2.2.2.1⟩).ne'
    exact exp_I_inj_on_Ioo hu.2.2.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2.2.1
      hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1 (mul_left_cancel₀ hc h2)
  have h5_eq : u 5 = v 5 := by
    have h3 := hcoord 3
    simp only [hopf6, Matrix.cons_val, h3_eq] at h3
    have hs : (Real.sin (v 3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hv.2.2.2.2.2.2.1
        (by linarith [hv.2.2.2.2.2.2.2.1, Real.pi_pos])).ne'
    exact exp_I_inj_on_Ioo hu.2.2.2.2.2.2.2.2.2.2.1 hu.2.2.2.2.2.2.2.2.2.2.2
      hv.2.2.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.2.2 (mul_left_cancel₀ hs h3)
  ext i
  fin_cases i
  · exact h0_eq
  · exact h1_eq
  · exact h2_eq
  · exact h3_eq
  · exact h4_eq
  · exact h5_eq

/-- Partial derivatives of `hopf6 u` along each coordinate `i : Fin 6`. -/
lemma fderiv_hopf6_single (u : Fin 6 → ℝ) (i : Fin 6) :
    fderiv ℝ hopf6 u (Pi.single i 1) =
      match i with
      | 0 => ![-(Real.sin (u 0) : ℂ) * Complex.exp (Complex.I * (u 1 : ℂ)),
               (Real.cos (u 0) : ℂ) * Complex.exp (Complex.I * (u 2 : ℂ)), 0, 0]
      | 1 => ![Complex.I * (Real.cos (u 0) : ℂ) * Complex.exp (Complex.I * (u 1 : ℂ)), 0, 0, 0]
      | 2 => ![0, Complex.I * (Real.sin (u 0) : ℂ) * Complex.exp (Complex.I * (u 2 : ℂ)), 0, 0]
      | 3 => ![0, 0, -(Real.sin (u 3) : ℂ) * Complex.exp (Complex.I * (u 4 : ℂ)),
               (Real.cos (u 3) : ℂ) * Complex.exp (Complex.I * (u 5 : ℂ))]
      | 4 => ![0, 0, Complex.I * (Real.cos (u 3) : ℂ) * Complex.exp (Complex.I * (u 4 : ℂ)), 0]
      | 5 => ![0, 0, 0,
               Complex.I * (Real.sin (u 3) : ℂ) * Complex.exp (Complex.I * (u 5 : ℂ))] := by
  have hdiff : DifferentiableAt ℝ hopf6 u := contDiff_hopf6.differentiable (by simp) u
  rw [fderiv_single_eq_deriv_update hdiff i]
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro j
  have hcos_mul : ∀ (t : ℝ) (c : ℂ),
      HasDerivAt (fun r : ℝ => (Real.cos r : ℂ) * c) (-(Real.sin t : ℂ) * c) t := by
    intro t c
    have h := (Real.hasDerivAt_cos t).smul_const c
    have hEq : (fun r : ℝ => Real.cos r • c) = fun r : ℝ => (Real.cos r : ℂ) * c := by
      ext r; simp [Complex.real_smul]
    rw [hEq] at h
    simpa [Complex.real_smul] using h
  have hsin_mul : ∀ (t : ℝ) (c : ℂ),
      HasDerivAt (fun r : ℝ => (Real.sin r : ℂ) * c) ((Real.cos t : ℂ) * c) t := by
    intro t c
    have h := (Real.hasDerivAt_sin t).smul_const c
    have hEq : (fun r : ℝ => Real.sin r • c) = fun r : ℝ => (Real.sin r : ℂ) * c := by
      ext r; simp [Complex.real_smul]
    rw [hEq] at h
    simpa [Complex.real_smul] using h
  have hexpI : ∀ (t : ℝ) (c : ℂ),
      HasDerivAt (fun r : ℝ => c * Complex.exp (Complex.I * (r : ℂ)))
        (Complex.I * c * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t c
    have hl : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I t := by
      have h := (hasDerivAt_id' t).smul_const Complex.I
      have hEq : (fun r : ℝ => r • Complex.I) = fun r : ℝ => Complex.I * (r : ℂ) := by
        ext r; simp [Complex.real_smul, mul_comm]
      rw [hEq] at h
      simpa using h
    have hcomp := (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).hasFDerivAt.restrictScalars ℝ
      |>.comp_hasDerivAt t hl
    let Lc : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    have hmul := Lc.hasFDerivAt.comp_hasDerivAt t hcomp
    have hval : Lc ((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (Complex.I * (t : ℂ))))) Complex.I) =
        Complex.I * c * Complex.exp (Complex.I * (t : ℂ)) := by
      change c * (Complex.I * Complex.exp (Complex.I * (t : ℂ))) = _
      ring
    rw [hval] at hmul
    exact hmul
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hopf6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  · exact hcos_mul (u 0) _
  · exact hsin_mul (u 0) _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hexpI (u 1) (Real.cos (u 0) : ℂ)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hexpI (u 2) (Real.sin (u 0) : ℂ)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hcos_mul (u 3) _
  · exact hsin_mul (u 3) _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hexpI (u 4) (Real.cos (u 3) : ℂ)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hexpI (u 5) (Real.sin (u 3) : ℂ)

/-- Hopf volume density `cos u₀ sin u₀ cos u₃ sin u₃`. -/
noncomputable def hopfDens (u : Fin 6 → ℝ) : ℝ :=
  Real.cos (u 0) * Real.sin (u 0) * Real.cos (u 3) * Real.sin (u 3)

lemma hopfDens_pos_on {u : Fin 6 → ℝ} (hu : u ∈ U_hopf) : 0 < hopfDens u := by
  unfold hopfDens
  have hc0 : 0 < Real.cos (u 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2.1⟩
  have hs0 : 0 < Real.sin (u 0) :=
    Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2.1, Real.pi_pos])
  have hc3 : 0 < Real.cos (u 3) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.2.2.2.2.2.2.1, Real.pi_pos], hu.2.2.2.2.2.2.2.1⟩
  have hs3 : 0 < Real.sin (u 3) :=
    Real.sin_pos_of_pos_of_lt_pi hu.2.2.2.2.2.2.1
      (by linarith [hu.2.2.2.2.2.2.2.1, Real.pi_pos])
  positivity

lemma gramMatrix_hopf6_det (u : Fin 6 → ℝ) :
    (gramMatrix hopf6 u).det = (hopfDens u) ^ 2 := by
  have hexp_re_im : ∀ t : ℝ,
      (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t ∧
      (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
    intro t
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have hmat : gramMatrix hopf6 u =
      Matrix.diagonal ![1, (Real.cos (u 0)) ^ 2, (Real.sin (u 0)) ^ 2,
                        1, (Real.cos (u 3)) ^ 2, (Real.sin (u 3)) ^ 2] := by
    ext i j
    simp only [gramMatrix, Matrix.of_apply, fderiv_hopf6_single]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, realInner, Fin.sum_univ_four,
        Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im,
        (hexp_re_im (u 1)).1, (hexp_re_im (u 1)).2,
        (hexp_re_im (u 2)).1, (hexp_re_im (u 2)).2,
        (hexp_re_im (u 4)).1, (hexp_re_im (u 4)).2,
        (hexp_re_im (u 5)).1, (hexp_re_im (u 5)).2] <;>
      first
      | linear_combination Real.sin (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 1) +
          Real.cos (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 2) + Real.cos_sq_add_sin_sq (u 0)
      | linear_combination Real.cos (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 1)
      | linear_combination Real.sin (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 2)
      | linear_combination Real.sin (u 3) ^ 2 * Real.cos_sq_add_sin_sq (u 4) +
          Real.cos (u 3) ^ 2 * Real.cos_sq_add_sin_sq (u 5) + Real.cos_sq_add_sin_sq (u 3)
      | linear_combination Real.cos (u 3) ^ 2 * Real.cos_sq_add_sin_sq (u 4)
      | linear_combination Real.sin (u 3) ^ 2 * Real.cos_sq_add_sin_sq (u 5)
      | ring
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_six]
  change 1 * Real.cos (u 0) ^ 2 * Real.sin (u 0) ^ 2 *
      1 * Real.cos (u 3) ^ 2 * Real.sin (u 3) ^ 2 = (hopfDens u) ^ 2
  unfold hopfDens
  ring

lemma σ0_compl_hopf6_eq_zero :
    σ0 {p : M0 | p.1 ∉ hopf6 '' U_hopf} = 0 := by
  have h11 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hsub : {p : M0 | p.1 ∉ hopf6 '' U_hopf} ⊆
      ⋃ j : Fin 4, {p : M0 | (p.1 j).im = 0} := by
    intro p hp
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hne
    have hS3 : ∀ w0 w1 : ℂ, Complex.normSq w0 + Complex.normSq w1 = 1 →
        w0.im ≠ 0 → w1.im ≠ 0 →
        ∃ r t1 t2 : ℝ,
          0 < r ∧ r < Real.pi / 2 ∧
          0 < t1 ∧ t1 < 2 * Real.pi ∧
          0 < t2 ∧ t2 < 2 * Real.pi ∧
          (Real.cos r : ℂ) * Complex.exp (Complex.I * (t1 : ℂ)) = w0 ∧
          (Real.sin r : ℂ) * Complex.exp (Complex.I * (t2 : ℂ)) = w1 := by
      intro w0 w1 hw h0im h1im
      have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr (fun h => h0im (by simp [h]))
      have hw1_pos : 0 < ‖w1‖ := norm_pos_iff.mpr (fun h => h1im (by simp [h]))
      have h0lt : ‖w0‖ < 1 := by
        have hsq : ‖w0‖ ^ 2 < 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          have h1sq : 0 < Complex.normSq w1 := by
            rw [Complex.normSq_eq_norm_sq]; positivity
          linarith
        nlinarith [norm_nonneg w0]
      let r : ℝ := Real.arccos ‖w0‖
      have hr0 : 0 < r := Real.arccos_pos.mpr h0lt
      have hr1 : r < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hw0_pos
      have harg : ∀ w : ℂ, w.im ≠ 0 →
          ∃ t : ℝ, 0 < t ∧ t < 2 * Real.pi ∧
            (‖w‖ : ℂ) * Complex.exp (Complex.I * (t : ℂ)) = w := by
        intro w hwim
        have ha0 : Complex.arg w ≠ 0 := by
          intro hzero
          have hmul := Complex.norm_mul_exp_arg_mul_I w
          simp [hzero] at hmul
          have : w.im = 0 := by rw [← hmul]; simp
          exact hwim this
        by_cases hpos : 0 < Complex.arg w
        · refine ⟨Complex.arg w, hpos, by linarith [Complex.arg_le_pi w, Real.pi_pos], ?_⟩
          rw [mul_comm Complex.I]
          exact Complex.norm_mul_exp_arg_mul_I w
        · have hneg : Complex.arg w < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha0
          refine ⟨Complex.arg w + 2 * Real.pi,
            by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos],
            by linarith, ?_⟩
          rw [Complex.ofReal_add, mul_add, Complex.exp_add]
          have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
            rw [mul_comm Complex.I]; push_cast; exact Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one, mul_comm Complex.I]
          exact Complex.norm_mul_exp_arg_mul_I w
      obtain ⟨t1, ht10, ht11, ht1eq⟩ := harg w0 h0im
      obtain ⟨t2, ht20, ht21, ht2eq⟩ := harg w1 h1im
      refine ⟨r, t1, t2, hr0, hr1, ht10, ht11, ht20, ht21, ?_, ?_⟩
      · rw [Real.cos_arccos (by linarith [norm_nonneg w0]) h0lt.le]
        exact ht1eq
      · have hsin : Real.sin r = ‖w1‖ := by
          rw [Real.sin_arccos]
          have hsq : 1 - ‖w0‖ ^ 2 = ‖w1‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
          rw [hsq, Real.sqrt_sq (norm_nonneg w1)]
        rw [hsin]
        exact ht2eq
    have hpM := (mem_M0_iff p.1).mp p.2
    obtain ⟨r1, t1, t2, hr10, hr11, ht10, ht11, ht20, ht21, h10, h11'⟩ :=
      hS3 (p.1 0) (p.1 1) hpM.1 (hne 0) (hne 1)
    obtain ⟨r2, t3, t4, hr20, hr21, ht30, ht31, ht40, ht41, h20, h21⟩ :=
      hS3 (p.1 2) (p.1 3) hpM.2 (hne 2) (hne 3)
    apply hp
    refine ⟨![r1, t1, t2, r2, t3, t4], ?_, ?_⟩
    · exact ⟨hr10, hr11, ht10, ht11, ht20, ht21, hr20, hr21, ht30, ht31, ht40, ht41⟩
    · ext i; fin_cases i
      · exact h10
      · exact h11'
      · exact h20
      · exact h21
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_iUnion_null_iff]
  intro j
  have hclosed : IsClosed {p : M0 | (p.1 j).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp ((continuous_apply j).comp continuous_subtype_val))
      continuous_const
  rw [σ0, stereoMeas, MeasureTheory.Measure.map_apply (continuous_stereo6Sub h11 h11).measurable
    hclosed.measurableSet]
  refine (MeasureTheory.withDensity_apply_eq_zero' measurable_stereoDens.aemeasurable).mpr ?_
  have hpre : ∃ k : Fin 6,
      stereo6Sub 1 1 h11 h11 ⁻¹' {p : M0 | (p.1 j).im = 0} ⊆ {x : Fin 6 → ℝ | x k = 0} := by
    fin_cases j
    · refine ⟨0, fun x hx => ?_⟩
      change 1 * (2 * x 0) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 0 at hx
      have hD : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
      rcases div_eq_zero_iff.mp hx with h0 | h0
      · change x 0 = 0; linarith
      · exact absurd h0 hD
    · refine ⟨2, fun x hx => ?_⟩
      change 1 * (2 * x 2) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 0 at hx
      have hD : 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by positivity
      rcases div_eq_zero_iff.mp hx with h0 | h0
      · change x 2 = 0; linarith
      · exact absurd h0 hD
    · refine ⟨3, fun x hx => ?_⟩
      change 1 * (2 * x 3) / (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) = 0 at hx
      have hD : 1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≠ 0 := by positivity
      rcases div_eq_zero_iff.mp hx with h0 | h0
      · change x 3 = 0; linarith
      · exact absurd h0 hD
    · refine ⟨5, fun x hx => ?_⟩
      change 1 * (2 * x 5) / (1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) = 0 at hx
      have hD : 1 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 ≠ 0 := by positivity
      rcases div_eq_zero_iff.mp hx with h0 | h0
      · change x 5 = 0; linarith
      · exact absurd h0 hD
  obtain ⟨k, hk⟩ := hpre
  exact MeasureTheory.measure_mono_null (Set.inter_subset_right.trans hk) (volume_coord_eq_zero k 0)

/-- Hopf parametrization valued in the subtype `M0`. -/
noncomputable def hopf6Sub (u : Fin 6 → ℝ) : M0 :=
  ⟨hopf6 u, hopf6_mem_M0 u⟩

lemma continuous_hopf6Sub : Continuous hopf6Sub :=
  continuous_hopf6.subtype_mk _

lemma σ0_eq_map_hopf6 :
    σ0 = MeasureTheory.Measure.map hopf6Sub
      ((MeasureTheory.volume.restrict U_hopf).withDensity
        fun u => ENNReal.ofReal (hopfDens u)) := by
  ext A hA
  rw [MeasureTheory.Measure.map_apply continuous_hopf6Sub.measurable hA,
      MeasureTheory.withDensity_apply _ (hA.preimage continuous_hopf6Sub.measurable),
      MeasureTheory.Measure.restrict_restrict (hA.preimage continuous_hopf6Sub.measurable)]
  let E : Set (Fin 6 → ℝ) := hopf6Sub ⁻¹' A ∩ U_hopf
  have hE : MeasurableSet E :=
    (hA.preimage continuous_hopf6Sub.measurable).inter isOpen_U_hopf.measurableSet
  have hset : A ∩ {p : M0 | p.1 ∈ hopf6 '' U_hopf} = {p : M0 | p.1 ∈ hopf6 '' E} := by
    ext p
    constructor
    · rintro ⟨hpA, u, hu, hpu⟩
      refine ⟨u, ⟨?_, hu⟩, hpu⟩
      change hopf6Sub u ∈ A
      have : hopf6Sub u = p := Subtype.ext hpu
      rw [this]; exact hpA
    · rintro ⟨u, ⟨huA, huU⟩, hpu⟩
      have heq : hopf6Sub u = p := Subtype.ext hpu
      exact ⟨heq ▸ huA, u, huU, hpu⟩
  have h0 : σ0 A = σ0 (A ∩ {p : M0 | p.1 ∈ hopf6 '' U_hopf}) :=
    (measure_inter_eq_of_compl_zero _ σ0_compl_hopf6_eq_zero).symm
  rw [h0, hset, σ0_image_eq_lintegral_gram isOpen_U_hopf
    contDiff_hopf6.contDiffOn injOn_hopf6 (fun u _ => hopf6_mem_M0 u) hE
    Set.inter_subset_right]
  refine MeasureTheory.setLIntegral_congr_fun hE fun u hu => ?_
  rw [gramMatrix_hopf6_det u, Real.sqrt_sq (hopfDens_pos_on hu.2).le]

/-- Hopf coordinate integration formula for any continuous `g : M0 → ℂ`. -/
lemma integral_σ0_eq_hopf (g : M0 → ℂ) (hg : Continuous g) :
    ∫ p : M0, g p ∂σ0 =
      ∫ u in U_hopf, (hopfDens u : ℂ) * g (hopf6Sub u) ∂MeasureTheory.volume := by
  have hd_nn : Measurable (fun u : Fin 6 → ℝ => Real.toNNReal (hopfDens u)) := by
    refine Continuous.measurable (continuous_real_toNNReal.comp ?_)
    unfold hopfDens
    exact (((Real.continuous_cos.comp (continuous_apply 0)).mul
      (Real.continuous_sin.comp (continuous_apply 0))).mul
      (Real.continuous_cos.comp (continuous_apply 3))).mul
      (Real.continuous_sin.comp (continuous_apply 3))
  rw [σ0_eq_map_hopf6,
      MeasureTheory.integral_map continuous_hopf6Sub.measurable.aemeasurable
        hg.aestronglyMeasurable]
  change (∫ u, g (hopf6Sub u) ∂((MeasureTheory.volume.restrict U_hopf).withDensity
      fun u => (Real.toNNReal (hopfDens u) : ENNReal))) = _
  rw [integral_withDensity_eq_integral_smul hd_nn]
  refine MeasureTheory.setIntegral_congr_fun isOpen_U_hopf.measurableSet fun u hu => ?_
  change (Real.toNNReal (hopfDens u) : ℝ) • g (hopf6Sub u) = (hopfDens u : ℂ) * g (hopf6Sub u)
  rw [Real.coe_toNNReal _ (hopfDens_pos_on hu).le, Complex.real_smul]

/-- The open target region `{p ∈ M0 | 3/4 < |p₂|²}` has strictly positive `σ0`-measure. -/
lemma σ0_target_pos :
    0 < σ0 {p : M0 | (3 / 4 : ℝ) < Complex.normSq (p.1 2)} := by
  have h11 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hopen : IsOpen {p : M0 | (3 / 4 : ℝ) < Complex.normSq (p.1 2)} :=
    isOpen_lt continuous_const (Complex.continuous_normSq.comp
      ((continuous_apply 2).comp continuous_subtype_val))
  rw [σ0, stereoMeas, MeasureTheory.Measure.map_apply (continuous_stereo6Sub h11 h11).measurable
    hopen.measurableSet,
    MeasureTheory.withDensity_apply _ (hopen.measurableSet.preimage
      (continuous_stereo6Sub h11 h11).measurable)]
  let S : Set (Fin 6 → ℝ) := stereo6Sub 1 1 h11 h11 ⁻¹'
    {p : M0 | (3 / 4 : ℝ) < Complex.normSq (p.1 2)}
  have hS_open : IsOpen S := hopen.preimage (continuous_stereo6Sub h11 h11)
  have h0S : (0 : Fin 6 → ℝ) ∈ S := by
    change (3 / 4 : ℝ) < Complex.normSq (stereo6 1 1 0 2)
    have hval : stereo6 1 1 0 2 = 1 := by
      change stereo1 1 ![0, 0, 0] 0 = 1
      apply Complex.ext <;> simp [stereo1]
    rw [hval, Complex.normSq_one]
    norm_num
  have hpos_vol : 0 < MeasureTheory.volume S := hS_open.measure_pos MeasureTheory.volume ⟨0, h0S⟩
  have hne : (∫⁻ x in S, ENNReal.ofReal (stereoDens x) ∂MeasureTheory.volume) ≠ 0 := by
    intro hzero
    have hae := (MeasureTheory.lintegral_eq_zero_iff measurable_stereoDens).mp hzero
    have hae' : ∀ᵐ x ∂(MeasureTheory.volume.restrict S), False := by
      filter_upwards [hae] with x hx
      have hpos : 0 < ENNReal.ofReal (stereoDens x) :=
        ENNReal.ofReal_pos.mpr (stereoDens_pos x)
      exact hpos.ne' hx
    have hvol0 : MeasureTheory.volume S = 0 := by
      have h0 : MeasureTheory.volume.restrict S {a | ¬False} = 0 :=
        MeasureTheory.ae_iff.mp hae'
      simpa using h0
    exact hpos_vol.ne' hvol0
  exact pos_iff_ne_zero.mpr hne

/-- Any single-point fiber `{p ∈ M0 | (p₀, p₁) = (a, b)}` has `σ0`-measure zero. -/
lemma σ0_fiber_zero (a b : ℂ) :
    σ0 {p : M0 | p.1 0 = a ∧ p.1 1 = b} = 0 := by
  have h11 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hclosed : IsClosed {p : M0 | p.1 0 = a ∧ p.1 1 = b} :=
    (isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const).inter
      (isClosed_eq ((continuous_apply 1).comp continuous_subtype_val) continuous_const)
  rw [σ0, stereoMeas, MeasureTheory.Measure.map_apply (continuous_stereo6Sub h11 h11).measurable
    hclosed.measurableSet]
  refine (MeasureTheory.withDensity_apply_eq_zero' measurable_stereoDens.aemeasurable).mpr ?_
  by_cases hd : 1 + a.re = 0
  · have hemp : stereo6Sub 1 1 h11 h11 ⁻¹' {p : M0 | p.1 0 = a ∧ p.1 1 = b} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, _⟩
      have hD : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
      have hpos : 1 + (stereo6 1 1 x 0).re = 2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
        change 1 + 1 * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) /
          (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = _
        field_simp [hD.ne']; ring
      change stereo6 1 1 x 0 = a at h0
      rw [h0] at hpos
      have : (0 : ℝ) < 2 / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by positivity
      linarith
    rw [hemp, Set.inter_empty, MeasureTheory.measure_empty]
  · have hsub : stereo6Sub 1 1 h11 h11 ⁻¹' {p : M0 | p.1 0 = a ∧ p.1 1 = b} ⊆
        {x : Fin 6 → ℝ | x 0 = stereoInv1 1 ![a, b] 0} := by
      intro x ⟨h0, h1⟩
      change stereo6 1 1 x 0 = a at h0
      change stereo6 1 1 x 1 = b at h1
      have hpair : stereo1 1 ![x 0, x 1, x 2] = ![a, b] := by
        ext i; fin_cases i
        · exact h0
        · exact h1
      have hinv := congrArg (stereoInv1 1) hpair
      rw [stereoInv1_stereo1 h11 ![x 0, x 1, x 2]] at hinv
      exact congrFun hinv 0
    exact MeasureTheory.measure_mono_null (Set.inter_subset_right.trans hsub)
      (volume_coord_eq_zero 0 _)

/-! ### Module 3: `dbarDeriv` Calculus, Divergence-Freeness of `V2`, and Test Functions -/

/-- Diamond-free real Fréchet product rule for `ℂ`-valued functions via `re`/`im`. -/
lemma fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : E → ℂ} {p : E} (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) (v : E) :
    fderiv ℝ (fun z => φ z * ψ z) p v = fderiv ℝ φ p v * ψ p + φ p * fderiv ℝ ψ p v := by
  have hφr : HasFDerivAt (fun z => (φ z).re) (Complex.reCLM.comp (fderiv ℝ φ p)) p :=
    Complex.reCLM.hasFDerivAt.comp p hφ.hasFDerivAt
  have hφi : HasFDerivAt (fun z => (φ z).im) (Complex.imCLM.comp (fderiv ℝ φ p)) p :=
    Complex.imCLM.hasFDerivAt.comp p hφ.hasFDerivAt
  have hψr : HasFDerivAt (fun z => (ψ z).re) (Complex.reCLM.comp (fderiv ℝ ψ p)) p :=
    Complex.reCLM.hasFDerivAt.comp p hψ.hasFDerivAt
  have hψi : HasFDerivAt (fun z => (ψ z).im) (Complex.imCLM.comp (fderiv ℝ ψ p)) p :=
    Complex.imCLM.hasFDerivAt.comp p hψ.hasFDerivAt
  have hre : HasFDerivAt (fun z => (φ z * ψ z).re)
      (((φ p).re • Complex.reCLM.comp (fderiv ℝ ψ p) +
        (ψ p).re • Complex.reCLM.comp (fderiv ℝ φ p)) -
       ((φ p).im • Complex.imCLM.comp (fderiv ℝ ψ p) +
        (ψ p).im • Complex.imCLM.comp (fderiv ℝ φ p))) p := by
    have h := (hφr.mul hψr).sub (hφi.mul hψi)
    have hEq : (fun z => (φ z * ψ z).re) =
        ((fun z => (φ z).re) * (fun z => (ψ z).re)) -
        ((fun z => (φ z).im) * (fun z => (ψ z).im)) := by
      ext z; simp [Complex.mul_re]
    rw [hEq]
    have hD : fderiv ℝ (((fun z => (φ z).re) * (fun z => (ψ z).re)) -
        ((fun z => (φ z).im) * (fun z => (ψ z).im))) p =
        (((φ p).re • Complex.reCLM.comp (fderiv ℝ ψ p) +
          (ψ p).re • Complex.reCLM.comp (fderiv ℝ φ p)) -
         ((φ p).im • Complex.imCLM.comp (fderiv ℝ ψ p) +
          (ψ p).im • Complex.imCLM.comp (fderiv ℝ φ p))) := by
      exact h.fderiv
    rw [← hD]
    exact h.differentiableAt.hasFDerivAt
  have him : HasFDerivAt (fun z => (φ z * ψ z).im)
      (((φ p).re • Complex.imCLM.comp (fderiv ℝ ψ p) +
        (ψ p).im • Complex.reCLM.comp (fderiv ℝ φ p)) +
       ((φ p).im • Complex.reCLM.comp (fderiv ℝ ψ p) +
        (ψ p).re • Complex.imCLM.comp (fderiv ℝ φ p))) p := by
    have h := (hφr.mul hψi).add (hφi.mul hψr)
    have hEq : (fun z => (φ z * ψ z).im) =
        ((fun z => (φ z).re) * (fun z => (ψ z).im)) +
        ((fun z => (φ z).im) * (fun z => (ψ z).re)) := by
      ext z; simp [Complex.mul_im]
    rw [hEq]
    have hD : fderiv ℝ (((fun z => (φ z).re) * (fun z => (ψ z).im)) +
        ((fun z => (φ z).im) * (fun z => (ψ z).re))) p =
        (((φ p).re • Complex.imCLM.comp (fderiv ℝ ψ p) +
          (ψ p).im • Complex.reCLM.comp (fderiv ℝ φ p)) +
         ((φ p).im • Complex.reCLM.comp (fderiv ℝ ψ p) +
          (ψ p).re • Complex.imCLM.comp (fderiv ℝ φ p))) := by
      exact h.fderiv
    rw [← hD]
    exact h.differentiableAt.hasFDerivAt
  have hprod : DifferentiableAt ℝ (fun z => φ z * ψ z) p := by
    have hEq : (fun z => φ z * ψ z) =
        fun z => (φ z * ψ z).re • (1 : ℂ) + (φ z * ψ z).im • Complex.I := by
      ext z; apply Complex.ext <;> simp
    rw [hEq]
    exact (hre.differentiableAt.smul_const (1 : ℂ)).add
      (him.differentiableAt.smul_const Complex.I)
  apply Complex.ext
  · have h1 := (Complex.reCLM.hasFDerivAt.comp p hprod.hasFDerivAt).fderiv
    have h2 := hre.fderiv
    have h3 : (fderiv ℝ (fun z => φ z * ψ z) p v).re =
        fderiv ℝ (fun z => (φ z * ψ z).re) p v := by
      change (Complex.reCLM.comp (fderiv ℝ (fun z => φ z * ψ z) p)) v = _
      rw [← h1]; rfl
    rw [h2] at h3
    simp only [Complex.add_re, Complex.mul_re]
    simp at h3
    linarith
  · have h1 := (Complex.imCLM.hasFDerivAt.comp p hprod.hasFDerivAt).fderiv
    have h2 := him.fderiv
    have h3 : (fderiv ℝ (fun z => φ z * ψ z) p v).im =
        fderiv ℝ (fun z => (φ z * ψ z).im) p v := by
      change (Complex.imCLM.comp (fderiv ℝ (fun z => φ z * ψ z) p)) v = _
      rw [← h1]; rfl
    rw [h2] at h3
    simp only [Complex.add_im, Complex.mul_im]
    simp at h3
    linarith

lemma differentiableAt_mul_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : E → ℂ} {p : E} (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    DifferentiableAt ℝ (fun z => φ z * ψ z) p := by
  have hφr := Complex.reCLM.differentiableAt.comp p hφ
  have hφi := Complex.imCLM.differentiableAt.comp p hφ
  have hψr := Complex.reCLM.differentiableAt.comp p hψ
  have hψi := Complex.imCLM.differentiableAt.comp p hψ
  have hre : DifferentiableAt ℝ (fun z => (φ z * ψ z).re) p := by
    have hEq : (fun z => (φ z * ψ z).re) = fun z => (φ z).re * (ψ z).re - (φ z).im * (ψ z).im := by
      ext z; simp [Complex.mul_re]
    rw [hEq]; exact (hφr.mul hψr).sub (hφi.mul hψi)
  have him : DifferentiableAt ℝ (fun z => (φ z * ψ z).im) p := by
    have hEq : (fun z => (φ z * ψ z).im) = fun z => (φ z).re * (ψ z).im + (φ z).im * (ψ z).re := by
      ext z; simp [Complex.mul_im]
    rw [hEq]; exact (hφr.mul hψi).add (hφi.mul hψr)
  have hEq : (fun z => φ z * ψ z) =
      fun z => (φ z * ψ z).re • (1 : ℂ) + (φ z * ψ z).im • Complex.I := by
    ext z; apply Complex.ext <;> simp
  rw [hEq]
  exact (hre.smul_const (1 : ℂ)).add (him.smul_const Complex.I)

lemma contDiff_mul_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : E → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => φ z * ψ z) := by
  have hφr := Complex.reCLM.contDiff.comp hφ
  have hφi := Complex.imCLM.contDiff.comp hφ
  have hψr := Complex.reCLM.contDiff.comp hψ
  have hψi := Complex.imCLM.contDiff.comp hψ
  have hEq : (fun z => φ z * ψ z) =
      fun z => ((φ z).re * (ψ z).re - (φ z).im * (ψ z).im) • (1 : ℂ) +
               ((φ z).re * (ψ z).im + (φ z).im * (ψ z).re) • Complex.I := by
    ext z; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hEq]
  exact (((hφr.mul hψr).sub (hφi.mul hψi)).smul contDiff_const).add
    (((hφr.mul hψi).add (hφi.mul hψr)).smul contDiff_const)

lemma dbarDeriv_mul (V : (Fin 4 → ℂ) → (Fin 4 → ℂ)) {φ ψ : (Fin 4 → ℂ) → ℂ} {p : Fin 4 → ℂ}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    dbarDeriv V (fun z => φ z * ψ z) p = dbarDeriv V φ p * ψ p + φ p * dbarDeriv V ψ p := by
  simp only [dbarDeriv, fderiv_mul_apply hφ hψ]
  ring

lemma dbarDeriv_holomorphic (V : (Fin 4 → ℂ) → (Fin 4 → ℂ)) {φ : (Fin 4 → ℂ) → ℂ} {p : Fin 4 → ℂ}
    (hφ : DifferentiableAt ℂ φ p) :
    dbarDeriv V φ p = 0 := by
  have hfd : fderiv ℝ φ p = (fderiv ℂ φ p).restrictScalars ℝ :=
    (hφ.hasFDerivAt.restrictScalars ℝ).fderiv
  have hI : fderiv ℝ φ p (Complex.I • V p) = Complex.I * fderiv ℝ φ p (V p) := by
    rw [hfd]
    change fderiv ℂ φ p (Complex.I • V p) = Complex.I * fderiv ℂ φ p (V p)
    rw [map_smul, smul_eq_mul]
  rw [dbarDeriv, hI]
  linear_combination (1 / 2 : ℂ) * fderiv ℝ φ p (V p) * Complex.I_sq

lemma dbarDeriv_conj_coord (V : (Fin 4 → ℂ) → (Fin 4 → ℂ)) (j : Fin 4) (p : Fin 4 → ℂ) :
    dbarDeriv V (fun z => starRingEnd ℂ (z j)) p = starRingEnd ℂ (V p j) := by
  let L : (Fin 4 → ℂ) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)
  have hfd : fderiv ℝ (fun z : Fin 4 → ℂ => starRingEnd ℂ (z j)) p = L := L.hasFDerivAt.fderiv
  rw [dbarDeriv, hfd]
  change (1 / 2 : ℂ) * (starRingEnd ℂ (V p j) +
    Complex.I * starRingEnd ℂ (Complex.I * V p j)) = starRingEnd ℂ (V p j)
  rw [map_mul, Complex.conj_I]
  linear_combination -(1 / 2 : ℂ) * starRingEnd ℂ (V p j) * Complex.I_sq

lemma contDiff_dbarDeriv (V : (Fin 4 → ℂ) → (Fin 4 → ℂ)) (φ : (Fin 4 → ℂ) → ℂ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (dbarDeriv V φ) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ φ p (V p)) := hfd.clm_apply hV
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ φ p (Complex.I • V p)) :=
    hfd.clm_apply (mulICLM.contDiff.comp hV)
  change ContDiff ℝ (⊤ : ℕ∞) (fun p => (1 / 2 : ℂ) * (fderiv ℝ φ p (V p) +
    Complex.I * fderiv ℝ φ p (Complex.I • V p)))
  exact contDiff_mul_C contDiff_const (h1.add (contDiff_mul_C contDiff_const h2))

lemma dbarDeriv_V2_conj_monomial (a b : ℕ) (p : Fin 4 → ℂ) :
    dbarDeriv V2 (fun z => starRingEnd ℂ (z 0 ^ a * z 1 ^ b)) p = 0 := by
  have hc : ∀ (j : Fin 4) (n : ℕ),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (starRingEnd ℂ (z j)) ^ n) := by
    intro j n
    have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z j)) :=
      (Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)).contDiff
    induction n with
    | zero => simp only [pow_zero]; exact contDiff_const
    | succ m ihm =>
      have hEq' : (fun z : Fin 4 → ℂ => (starRingEnd ℂ (z j)) ^ (m + 1)) =
          fun z => (starRingEnd ℂ (z j)) ^ m * starRingEnd ℂ (z j) := by
        ext z; rw [pow_succ]
      rw [hEq']; exact contDiff_mul_C ihm hc1
  have hpow : ∀ (j : Fin 4) (n : ℕ), V2 p j = 0 →
      dbarDeriv V2 (fun z => (starRingEnd ℂ (z j)) ^ n) p = 0 := by
    intro j n hVj
    induction n with
    | zero =>
      simp [dbarDeriv]
    | succ k ih =>
      have hEq : (fun z : Fin 4 → ℂ => (starRingEnd ℂ (z j)) ^ (k + 1)) =
          fun z => (starRingEnd ℂ (z j)) ^ k * starRingEnd ℂ (z j) := by
        ext z; rw [pow_succ]
      rw [hEq]
      have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z j)) :=
        (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)).contDiff
      rw [dbarDeriv_mul V2 ((hc j k).differentiable (by simp) p) (hc1.differentiable (by simp) p),
          ih, dbarDeriv_conj_coord, hVj, map_zero, zero_mul, mul_zero, add_zero]
  have hEq : (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 0 ^ a * z 1 ^ b)) =
      fun z => (starRingEnd ℂ (z 0)) ^ a * (starRingEnd ℂ (z 1)) ^ b := by
    ext z; simp [map_mul, map_pow]
  rw [hEq]
  rw [dbarDeriv_mul V2 ((hc 0 a).differentiable (by simp) p)
        ((hc 1 b).differentiable (by simp) p),
      hpow 0 a (by simp [V2_apply]), hpow 1 b (by simp [V2_apply]), zero_mul, mul_zero, add_zero]

lemma dbarDeriv_V2_comp_normSq2 {F : ℝ → ℝ} {F' : ℝ} {p : Fin 4 → ℂ}
    (hF : HasDerivAt F F' (Complex.normSq (p 2))) :
    dbarDeriv V2 (fun z => (F (Complex.normSq (z 2)) : ℂ)) p = (F' : ℂ) * p 2 * p 3 := by
  have hFC : HasDerivAt (fun t : ℝ => (F t : ℂ)) (F' : ℂ) (Complex.normSq (p 2)) := by
    have h := hF.smul_const (1 : ℂ)
    have hEq : (fun t : ℝ => F t • (1 : ℂ)) = fun t => (F t : ℂ) := by ext t; simp
    rw [hEq] at h
    simpa using h
  have hcomp := hFC.hasFDerivAt.comp p (hasFDerivAt_normSq_coord 2 p)
  have hfd : fderiv ℝ (fun z : Fin 4 → ℂ => (F (Complex.normSq (z 2)) : ℂ)) p =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' : ℂ)).comp (dNormSqCoord 2 p) :=
    hcomp.fderiv
  rw [dbarDeriv, hfd]
  change (1 / 2 : ℂ) * (dNormSqCoord 2 p (V2 p) • (F' : ℂ) +
    Complex.I * (dNormSqCoord 2 p (Complex.I • V2 p) • (F' : ℂ))) = (F' : ℂ) * p 2 * p 3
  apply Complex.ext <;>
    simp [dNormSqCoord, V2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

/-- Integrating a continuous partial derivative over a 6D box with periodic/vanishing boundary. -/
lemma integral_deriv_update_box (a b : Fin 6 → ℝ) (hab : ∀ i, a i < b i) (k : Fin 6)
    (H H' : (Fin 6 → ℝ) → ℂ)
    (hH_cont : Continuous H) (hH'_cont : Continuous H')
    (hderiv : ∀ u, HasDerivAt (fun t => H (Function.update u k t)) (H' u) (u k))
    (hbdry : ∀ u, H (Function.update u k (b k)) = H (Function.update u k (a k))) :
    ∫ u in {u : Fin 6 → ℝ | ∀ i, a i < u i ∧ u i < b i}, H' u ∂MeasureTheory.volume = 0 := by
  let box : Set (Fin 6 → ℝ) := {u | ∀ i, a i < u i ∧ u i < b i}
  let box' : Set (Fin 5 → ℝ) :=
    {y | ∀ j, a (k.succAbove j) < y j ∧ y j < b (k.succAbove j)}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) k
  have he := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) k).symm
  have hpre : e.symm ⁻¹' box = Set.Ioo (a k) (b k) ×ˢ box' := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, box, box', Set.mem_ofPred_eq, e]
    constructor
    · intro h
      refine ⟨by simpa using h k, fun j => by simpa using h (k.succAbove j)⟩
    · rintro ⟨hk, hj⟩ i
      refine k.succAboveCases ?_ ?_ i
      · simpa using hk
      · intro j; simpa using hj j
  have hcont_esymm : Continuous e.symm := by
    rw [continuous_pi_iff]
    intro i
    refine k.succAboveCases ?_ ?_ i
    · simpa [e] using continuous_fst
    · intro j
      have hEq : (fun p : ℝ × (Fin 5 → ℝ) => e.symm p (k.succAbove j)) = fun p => p.2 j := by
        ext p; simp [e]
      rw [hEq]
      exact (continuous_apply j).comp continuous_snd
  have hEq1 : (∫ u in box, H' u ∂MeasureTheory.volume) =
      ∫ p in e.symm ⁻¹' box, H' (e.symm p) ∂MeasureTheory.volume :=
    (he.setIntegral_preimage_emb e.symm.measurableEmbedding H' box).symm
  rw [hEq1, hpre, MeasureTheory.Measure.volume_eq_prod]
  have hK : IsCompact (Set.Icc (a k) (b k) ×ˢ
      Set.univ.pi fun j : Fin 5 => Set.Icc (a (k.succAbove j)) (b (k.succAbove j))) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsubK : Set.Ioo (a k) (b k) ×ˢ box' ⊆ Set.Icc (a k) (b k) ×ˢ
      Set.univ.pi fun j : Fin 5 => Set.Icc (a (k.succAbove j)) (b (k.succAbove j)) := by
    rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, hy⟩
    exact ⟨⟨ht1.le, ht2.le⟩, fun j _ => ⟨(hy j).1.le, (hy j).2.le⟩⟩
  have hint : MeasureTheory.IntegrableOn (fun p => H' (e.symm p))
      (Set.Ioo (a k) (b k) ×ˢ box') (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact ((hH'_cont.comp hcont_esymm).continuousOn.integrableOn_compact hK).mono_set hsubK
  have hint' : MeasureTheory.Integrable (fun p => H' (e.symm p))
      ((MeasureTheory.volume.restrict (Set.Ioo (a k) (b k))).prod
        (MeasureTheory.volume.restrict box')) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hint
  rw [← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.integral_prod_symm _ hint']
  have hinner : ∀ y : Fin 5 → ℝ,
      (∫ t in Set.Ioo (a k) (b k), H' (e.symm (t, y)) ∂MeasureTheory.volume) = 0 := by
    intro y
    let u0 : Fin 6 → ℝ := e.symm (0, y)
    have hupd : ∀ t : ℝ, e.symm (t, y) = Function.update u0 k t := by
      intro t
      ext i
      refine k.succAboveCases ?_ ?_ i
      · simp [e, u0]
      · intro j; simp [e, u0, Fin.succAbove_ne]
    simp_rw [hupd]
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (hab k).le]
    have hd_all : ∀ t ∈ Set.uIcc (a k) (b k),
        HasDerivAt (fun r => H (Function.update u0 k r)) (H' (Function.update u0 k t)) t := by
      intro t _
      have h := hderiv (Function.update u0 k t)
      simp only [Function.update_self, Function.update_idem] at h
      exact h
    have hc_upd : Continuous (fun t : ℝ => Function.update u0 k t) := by
      rw [continuous_pi_iff]
      intro i
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact continuous_id'
      · simp [hi, continuous_const]
    have hint_1d : IntervalIntegrable (fun t => H' (Function.update u0 k t))
        MeasureTheory.volume (a k) (b k) :=
      (hH'_cont.comp hc_upd).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_all hint_1d, hbdry u0, sub_self]
  simp [hinner]

/-- Exact Hopf-coordinate representation of `cos u₃ sin u₃ • V2 (hopf6 u)`. -/
lemma cos_sin_smul_V2_hopf6 (u : Fin 6 → ℝ) :
    (Real.cos (u 3) * Real.sin (u 3)) • V2 (hopf6 u) =
      (-Real.cos (u 4 + u 5) * Real.cos (u 3) * Real.sin (u 3)) •
        fderiv ℝ hopf6 u (Pi.single 3 1) +
      (-Real.sin (u 4 + u 5) * Real.sin (u 3) ^ 2) •
        fderiv ℝ hopf6 u (Pi.single 4 1) +
      (Real.sin (u 4 + u 5) * Real.cos (u 3) ^ 2) •
        fderiv ℝ hopf6 u (Pi.single 5 1) := by
  have hexp : ∀ t : ℝ,
      (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t ∧
      (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
    intro t
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, V2_apply, fderiv_hopf6_single, hopf6]
  fin_cases j
  · simp
  · simp
  · apply Complex.ext <;>
      simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im,
        (hexp (u 4)).1, (hexp (u 4)).2, (hexp (u 5)).1, (hexp (u 5)).2,
        Real.cos_add, Real.sin_add] <;>
      first
      | linear_combination -Real.cos (u 3) * Real.sin (u 3) ^ 2 * Real.cos (u 5) *
          Real.cos_sq_add_sin_sq (u 4)
      | linear_combination Real.cos (u 3) * Real.sin (u 3) ^ 2 * Real.sin (u 5) *
          Real.cos_sq_add_sin_sq (u 4)
  · apply Complex.ext <;>
      simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im,
        (hexp (u 4)).1, (hexp (u 4)).2, (hexp (u 5)).1, (hexp (u 5)).2,
        Real.cos_add, Real.sin_add] <;>
      first
      | linear_combination Real.cos (u 3) ^ 2 * Real.sin (u 3) * Real.cos (u 4) *
          Real.cos_sq_add_sin_sq (u 5)
      | linear_combination -Real.cos (u 3) ^ 2 * Real.sin (u 3) * Real.sin (u 4) *
          Real.cos_sq_add_sin_sq (u 5)

/-- Exact Hopf-coordinate representation of `cos u₃ sin u₃ • (I • V2 (hopf6 u))`. -/
lemma cos_sin_smul_I_V2_hopf6 (u : Fin 6 → ℝ) :
    (Real.cos (u 3) * Real.sin (u 3)) • (Complex.I • V2 (hopf6 u)) =
      (-Real.sin (u 4 + u 5) * Real.cos (u 3) * Real.sin (u 3)) •
        fderiv ℝ hopf6 u (Pi.single 3 1) +
      (Real.cos (u 4 + u 5) * Real.sin (u 3) ^ 2) •
        fderiv ℝ hopf6 u (Pi.single 4 1) +
      (-Real.cos (u 4 + u 5) * Real.cos (u 3) ^ 2) •
        fderiv ℝ hopf6 u (Pi.single 5 1) := by
  have hexp : ∀ t : ℝ,
      (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t ∧
      (Complex.exp (Complex.I * (t : ℂ))).im = Real.sin t := by
    intro t
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, V2_apply, fderiv_hopf6_single, hopf6]
  fin_cases j
  · simp
  · simp
  · apply Complex.ext <;>
      simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.add_re, Complex.add_im,
        Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im,
        (hexp (u 4)).1, (hexp (u 4)).2, (hexp (u 5)).1, (hexp (u 5)).2,
        Real.cos_add, Real.sin_add] <;>
      first
      | linear_combination -Real.cos (u 3) * Real.sin (u 3) ^ 2 * Real.sin (u 5) *
          Real.cos_sq_add_sin_sq (u 4)
      | linear_combination -Real.cos (u 3) * Real.sin (u 3) ^ 2 * Real.cos (u 5) *
          Real.cos_sq_add_sin_sq (u 4)
  · apply Complex.ext <;>
      simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.add_re, Complex.add_im,
        Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im,
        (hexp (u 4)).1, (hexp (u 4)).2, (hexp (u 5)).1, (hexp (u 5)).2,
        Real.cos_add, Real.sin_add] <;>
      first
      | linear_combination Real.cos (u 3) ^ 2 * Real.sin (u 3) * Real.sin (u 4) *
          Real.cos_sq_add_sin_sq (u 5)
      | linear_combination Real.cos (u 3) ^ 2 * Real.sin (u 3) * Real.cos (u 4) *
          Real.cos_sq_add_sin_sq (u 5)

/-- `V2` is divergence-free with respect to `σ0`: `∫ dbarDeriv V2 Φ dσ0 = 0` for all smooth `Φ`. -/
lemma integral_dbarDeriv_V2_eq_zero (Φ : (Fin 4 → ℂ) → ℂ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ∫ p : M0, dbarDeriv V2 Φ p.1 ∂σ0 = 0 := by
  have hd_cont : Continuous (fun p : M0 => dbarDeriv V2 Φ p.1) :=
    (contDiff_dbarDeriv V2 Φ V2CLM.contDiff hΦ).continuous.comp continuous_subtype_val
  rw [integral_σ0_eq_hopf _ hd_cont]
  let g : (Fin 6 → ℝ) → ℂ := fun u => Φ (hopf6 u)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hΦ.comp contDiff_hopf6
  let c01 : (Fin 6 → ℝ) → ℂ := fun u => ((Real.cos (u 0) * Real.sin (u 0) : ℝ) : ℂ)
  let e45 : (Fin 6 → ℝ) → ℂ := fun u => Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ))
  let H3 : (Fin 6 → ℝ) → ℂ := fun u =>
    -(1 / 2 : ℂ) * c01 u * e45 u * ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * g u
  let H4 : (Fin 6 → ℝ) → ℂ := fun u =>
    (1 / 2 : ℂ) * Complex.I * c01 u * e45 u * ((Real.sin (u 3) ^ 2 : ℝ) : ℂ) * g u
  let H5 : (Fin 6 → ℝ) → ℂ := fun u =>
    -(1 / 2 : ℂ) * Complex.I * c01 u * e45 u * ((Real.cos (u 3) ^ 2 : ℝ) : ℂ) * g u
  let dg : Fin 6 → (Fin 6 → ℝ) → ℂ := fun k u => fderiv ℝ g u (Pi.single k 1)
  have hdg_eq : ∀ (k : Fin 6) (u : Fin 6 → ℝ),
      dg k u = fderiv ℝ Φ (hopf6 u) (fderiv ℝ hopf6 u (Pi.single k 1)) := by
    intro k u
    have hcomp := fderiv_comp u (hΦ.differentiable (by simp) (hopf6 u))
      (contDiff_hopf6.differentiable (by simp) u)
    change fderiv ℝ (Φ ∘ hopf6) u (Pi.single k 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
  have hdg_deriv : ∀ (k : Fin 6) (u : Fin 6 → ℝ),
      HasDerivAt (fun t => g (Function.update u k t)) (dg k u) (u k) := by
    intro k u
    have hdiff := hg_cd.differentiable (by simp) u
    have hdiff' : HasFDerivAt g (fderiv ℝ g u) (Function.update u k (u k)) := by
      simpa [Function.update_eq_self] using hdiff.hasFDerivAt
    have hu : HasDerivAt (fun t : ℝ => Function.update u k t) (Pi.single k 1) (u k) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = k
      · subst hj; simpa using hasDerivAt_id' (u j)
      · simpa [hj] using hasDerivAt_const (u k) (u j)
    exact hdiff'.comp_hasDerivAt (u k) hu
  let H3' : (Fin 6 → ℝ) → ℂ := fun u =>
    -(1 / 2 : ℂ) * c01 u * e45 u * (((Real.cos (u 3) ^ 2 - Real.sin (u 3) ^ 2 : ℝ) : ℂ) * g u +
      ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * dg 3 u)
  let H4' : (Fin 6 → ℝ) → ℂ := fun u =>
    (1 / 2 : ℂ) * c01 u * e45 u * (-((Real.sin (u 3) ^ 2 : ℝ) : ℂ) * g u +
      Complex.I * ((Real.sin (u 3) ^ 2 : ℝ) : ℂ) * dg 4 u)
  let H5' : (Fin 6 → ℝ) → ℂ := fun u =>
    (1 / 2 : ℂ) * c01 u * e45 u * (((Real.cos (u 3) ^ 2 : ℝ) : ℂ) * g u -
      Complex.I * ((Real.cos (u 3) ^ 2 : ℝ) : ℂ) * dg 5 u)
  have hmulD : ∀ {f1 f2 : ℝ → ℂ} {d1 d2 : ℂ} {t : ℝ},
      HasDerivAt f1 d1 t → HasDerivAt f2 d2 t →
      HasDerivAt (fun r => f1 r * f2 r) (d1 * f2 t + f1 t * d2) t := by
    intro f1 f2 d1 d2 t h1 h2
    have hfd := fderiv_mul_apply h1.differentiableAt h2.differentiableAt (1 : ℝ)
    have hdiff := differentiableAt_mul_C h1.differentiableAt h2.differentiableAt
    have h1' : fderiv ℝ f1 t 1 = d1 := by rw [h1.hasFDerivAt.fderiv]; simp
    have h2' : fderiv ℝ f2 t 1 = d2 := by rw [h2.hasFDerivAt.fderiv]; simp
    rw [h1', h2'] at hfd
    have h := hdiff.hasFDerivAt.hasDerivAt
    rw [hfd] at h
    exact h
  have hderiv3 : ∀ u, HasDerivAt (fun t => H3 (Function.update u 3 t)) (H3' u) (u 3) := by
    intro u
    have hcs : HasDerivAt (fun t : ℝ => ((Real.cos t * Real.sin t : ℝ) : ℂ))
        ((Real.cos (u 3) ^ 2 - Real.sin (u 3) ^ 2 : ℝ) : ℂ) (u 3) := by
      have hr : HasDerivAt (fun t : ℝ => Real.cos t * Real.sin t)
          (Real.cos (u 3) ^ 2 - Real.sin (u 3) ^ 2) (u 3) :=
        hasDerivAt_eq_deriv ((Real.hasDerivAt_cos (u 3)).mul (Real.hasDerivAt_sin (u 3))) (by ring)
      have h := hr.smul_const (1 : ℂ)
      have hEq : (fun t : ℝ => (Real.cos t * Real.sin t) • (1 : ℂ)) =
          fun t => ((Real.cos t * Real.sin t : ℝ) : ℂ) := by ext t; simp
      rw [hEq] at h; simpa using h
    have h1 := hmulD (hasDerivAt_const (u 3) (-(1 / 2 : ℂ) * c01 u * e45 u)) hcs
    have h2 := hmulD h1 (hdg_deriv 3 u)
    have hEqF : (fun t => H3 (Function.update u 3 t)) =
        fun t => -(1 / 2 : ℂ) * c01 u * e45 u *
          ((Real.cos t * Real.sin t : ℝ) : ℂ) * g (Function.update u 3 t) := by
      ext t; simp [H3, c01, e45]
    have hEqD : (0 * ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) +
        -(1 / 2 : ℂ) * c01 u * e45 u * ((Real.cos (u 3) ^ 2 - Real.sin (u 3) ^ 2 : ℝ) : ℂ)) * g u +
        -(1 / 2 : ℂ) * c01 u * e45 u * ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * dg 3 u =
        H3' u := by
      dsimp only [H3']; ring
    rw [hEqF, ← hEqD]
    simpa [Function.update_self] using h2
  have hexpShift : ∀ (s t : ℝ),
      HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((r + s : ℝ) : ℂ)))
        (Complex.I * Complex.exp (Complex.I * ((t + s : ℝ) : ℂ))) t := by
    intro s t
    have hl : HasDerivAt (fun r : ℝ => Complex.I * ((r + s : ℝ) : ℂ)) Complex.I t := by
      have h := ((hasDerivAt_id' t).add_const s).smul_const Complex.I
      have hEq : (fun r : ℝ => (r + s) • Complex.I) =
          fun r => Complex.I * ((r + s : ℝ) : ℂ) := by
        ext r; simp [Complex.real_smul, mul_comm]
      rw [hEq] at h; simpa using h
    have hcomp := (Complex.hasDerivAt_exp (Complex.I * ((t + s : ℝ) : ℂ))).hasFDerivAt
      |>.restrictScalars ℝ |>.comp_hasDerivAt t hl
    have hval : (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ
          (Complex.exp (Complex.I * ((t + s : ℝ) : ℂ))))) Complex.I =
        Complex.I * Complex.exp (Complex.I * ((t + s : ℝ) : ℂ)) := by
      change Complex.I * Complex.exp (Complex.I * ((t + s : ℝ) : ℂ)) = _
      rfl
    rw [hval] at hcomp
    exact hcomp
  have hderiv4 : ∀ u, HasDerivAt (fun t => H4 (Function.update u 4 t)) (H4' u) (u 4) := by
    intro u
    have he4 := hexpShift (u 5) (u 4)
    have h1 := hmulD (hasDerivAt_const (u 4) ((1 / 2 : ℂ) * Complex.I * c01 u)) he4
    have h2 := hmulD h1 (hasDerivAt_const (u 4) ((Real.sin (u 3) ^ 2 : ℝ) : ℂ))
    have h3 := hmulD h2 (hdg_deriv 4 u)
    have hEqF : (fun t => H4 (Function.update u 4 t)) =
        fun t => (1 / 2 : ℂ) * Complex.I * c01 u *
          Complex.exp (Complex.I * ((t + u 5 : ℝ) : ℂ)) *
          ((Real.sin (u 3) ^ 2 : ℝ) : ℂ) * g (Function.update u 4 t) := by
      ext t; simp [H4, c01, e45]
    have hEqD : ((0 * Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * Complex.I * c01 u *
          (Complex.I * Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)))) *
          ((Real.sin (u 3) ^ 2 : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Complex.I * c01 u *
          Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) * 0) * g u +
        (1 / 2 : ℂ) * Complex.I * c01 u *
          Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) *
          ((Real.sin (u 3) ^ 2 : ℝ) : ℂ) * dg 4 u = H4' u := by
      dsimp only [H4', e45]
      linear_combination (1 / 2 : ℂ) * c01 u *
        Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) *
        ((Real.sin (u 3) ^ 2 : ℝ) : ℂ) * g u * Complex.I_sq
    rw [hEqF, ← hEqD]
    simpa [Function.update_self] using h3
  have hderiv5 : ∀ u, HasDerivAt (fun t => H5 (Function.update u 5 t)) (H5' u) (u 5) := by
    intro u
    have he5 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((u 4 + r : ℝ) : ℂ)))
        (Complex.I * Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ))) (u 5) := by
      have h := hexpShift (u 4) (u 5)
      have hEq : (fun r : ℝ => Complex.exp (Complex.I * ((r + u 4 : ℝ) : ℂ))) =
          fun r => Complex.exp (Complex.I * ((u 4 + r : ℝ) : ℂ)) := by
        ext r; congr 2; ring
      rw [hEq, add_comm (u 5) (u 4)] at h
      exact h
    have h1 := hmulD (hasDerivAt_const (u 5) (-(1 / 2 : ℂ) * Complex.I * c01 u)) he5
    have h2 := hmulD h1 (hasDerivAt_const (u 5) ((Real.cos (u 3) ^ 2 : ℝ) : ℂ))
    have h3 := hmulD h2 (hdg_deriv 5 u)
    have hEqF : (fun t => H5 (Function.update u 5 t)) =
        fun t => -(1 / 2 : ℂ) * Complex.I * c01 u *
          Complex.exp (Complex.I * ((u 4 + t : ℝ) : ℂ)) *
          ((Real.cos (u 3) ^ 2 : ℝ) : ℂ) * g (Function.update u 5 t) := by
      ext t; simp [H5, c01, e45]
    have hEqD : ((0 * Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) +
        -(1 / 2 : ℂ) * Complex.I * c01 u *
          (Complex.I * Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)))) *
          ((Real.cos (u 3) ^ 2 : ℝ) : ℂ) +
        -(1 / 2 : ℂ) * Complex.I * c01 u *
          Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) * 0) * g u +
        -(1 / 2 : ℂ) * Complex.I * c01 u *
          Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) *
          ((Real.cos (u 3) ^ 2 : ℝ) : ℂ) * dg 5 u = H5' u := by
      dsimp only [H5', e45]
      linear_combination -(1 / 2 : ℂ) * c01 u *
        Complex.exp (Complex.I * ((u 4 + u 5 : ℝ) : ℂ)) *
        ((Real.cos (u 3) ^ 2 : ℝ) : ℂ) * g u * Complex.I_sq
    rw [hEqF, ← hEqD]
    simpa [Function.update_self] using h3
  have hsum : ∀ u : Fin 6 → ℝ,
      (hopfDens u : ℂ) * dbarDeriv V2 Φ (hopf6 u) = H3' u + H4' u + H5' u := by
    intro u
    have hL1 := congrArg (fderiv ℝ Φ (hopf6 u)) (cos_sin_smul_V2_hopf6 u)
    have hL2 := congrArg (fderiv ℝ Φ (hopf6 u)) (cos_sin_smul_I_V2_hopf6 u)
    simp only [map_add, map_smul, ← hdg_eq] at hL1 hL2
    have he45_eq : e45 u = (Real.cos (u 4 + u 5) : ℂ) + Complex.I * (Real.sin (u 4 + u 5) : ℂ) := by
      dsimp only [e45]
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        mul_comm]
    have hcs_dbar : ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * dbarDeriv V2 Φ (hopf6 u) =
        (1 / 2 : ℂ) * (-(e45 u) * ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * dg 3 u +
          Complex.I * e45 u * ((Real.sin (u 3) ^ 2 : ℝ) : ℂ) * dg 4 u -
          Complex.I * e45 u * ((Real.cos (u 3) ^ 2 : ℝ) : ℂ) * dg 5 u) := by
      have h1 : ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * fderiv ℝ Φ (hopf6 u) (V2 (hopf6 u)) =
          ((-Real.cos (u 4 + u 5) * Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * dg 3 u +
          ((-Real.sin (u 4 + u 5) * Real.sin (u 3) ^ 2 : ℝ) : ℂ) * dg 4 u +
          ((Real.sin (u 4 + u 5) * Real.cos (u 3) ^ 2 : ℝ) : ℂ) * dg 5 u := by
        simpa [Complex.real_smul] using hL1
      have h2 : ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) *
          fderiv ℝ Φ (hopf6 u) (Complex.I • V2 (hopf6 u)) =
          ((-Real.sin (u 4 + u 5) * Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) * dg 3 u +
          ((Real.cos (u 4 + u 5) * Real.sin (u 3) ^ 2 : ℝ) : ℂ) * dg 4 u +
          ((-Real.cos (u 4 + u 5) * Real.cos (u 3) ^ 2 : ℝ) : ℂ) * dg 5 u := by
        simpa [Complex.real_smul] using hL2
      rw [dbarDeriv, show ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * (fderiv ℝ Φ (hopf6 u) (V2 (hopf6 u)) +
            Complex.I * fderiv ℝ Φ (hopf6 u) (Complex.I • V2 (hopf6 u)))) =
          (1 / 2 : ℂ) * (((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) *
              fderiv ℝ Φ (hopf6 u) (V2 (hopf6 u)) +
            Complex.I * (((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) *
              fderiv ℝ Φ (hopf6 u) (Complex.I • V2 (hopf6 u)))) by ring,
          h1, h2, he45_eq]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
      linear_combination -(1 / 2 : ℂ) * (Real.sin (u 4 + u 5) : ℂ) * (Real.sin (u 3) : ℂ) ^ 2 *
          dg 4 u * Complex.I_sq +
        (1 / 2 : ℂ) * (Real.sin (u 4 + u 5) : ℂ) * (Real.cos (u 3) : ℂ) ^ 2 *
          dg 5 u * Complex.I_sq
    have hhd : (hopfDens u : ℂ) = c01 u * ((Real.cos (u 3) * Real.sin (u 3) : ℝ) : ℂ) := by
      dsimp only [hopfDens, c01]; simp only [Complex.ofReal_mul]; ring
    rw [hhd, mul_assoc, hcs_dbar]
    dsimp only [H3', H4', H5']
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  let a : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]
  let b : Fin 6 → ℝ := ![Real.pi / 2, 2 * Real.pi, 2 * Real.pi,
                          Real.pi / 2, 2 * Real.pi, 2 * Real.pi]
  have hab : ∀ i : Fin 6, a i < b i := by
    intro i; fin_cases i <;> simp [a, b, Real.pi_pos]
  have hbox_eq : U_hopf = {u : Fin 6 → ℝ | ∀ i, a i < u i ∧ u i < b i} := by
    ext u
    simp only [U_hopf, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue]
    simp [a, b]
    tauto
  have hc_c01 : Continuous c01 :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_cos.comp (continuous_apply 0)).mul
        (Real.continuous_sin.comp (continuous_apply 0)))
  have hc_e45 : Continuous e45 :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply 4).add (continuous_apply 5))))
  have hc_g : Continuous g := hg_cd.continuous
  have hc_dg : ∀ k : Fin 6, Continuous (dg k) := fun k =>
    (hg_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  have hc_H3 : Continuous H3 :=
    (((continuous_const.mul hc_c01).mul hc_e45).mul
      (Complex.continuous_ofReal.comp
        ((Real.continuous_cos.comp (continuous_apply 3)).mul
          (Real.continuous_sin.comp (continuous_apply 3))))).mul hc_g
  have hc_H4 : Continuous H4 :=
    (((continuous_const.mul hc_c01).mul hc_e45).mul
      (Complex.continuous_ofReal.comp
        ((Real.continuous_sin.comp (continuous_apply 3)).pow 2))).mul hc_g
  have hc_H5 : Continuous H5 :=
    (((continuous_const.mul hc_c01).mul hc_e45).mul
      (Complex.continuous_ofReal.comp
        ((Real.continuous_cos.comp (continuous_apply 3)).pow 2))).mul hc_g
  have hc_H3' : Continuous H3' :=
    ((continuous_const.mul hc_c01).mul hc_e45).mul
      (((Complex.continuous_ofReal.comp
          (((Real.continuous_cos.comp (continuous_apply 3)).pow 2).sub
            ((Real.continuous_sin.comp (continuous_apply 3)).pow 2))).mul hc_g).add
       ((Complex.continuous_ofReal.comp
          ((Real.continuous_cos.comp (continuous_apply 3)).mul
            (Real.continuous_sin.comp (continuous_apply 3)))).mul (hc_dg 3)))
  have hc_H4' : Continuous H4' :=
    ((continuous_const.mul hc_c01).mul hc_e45).mul
      ((((Complex.continuous_ofReal.comp
          ((Real.continuous_sin.comp (continuous_apply 3)).pow 2)).neg).mul hc_g).add
       ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((Real.continuous_sin.comp (continuous_apply 3)).pow 2))).mul (hc_dg 4)))
  have hc_H5' : Continuous H5' :=
    ((continuous_const.mul hc_c01).mul hc_e45).mul
      (((Complex.continuous_ofReal.comp
          ((Real.continuous_cos.comp (continuous_apply 3)).pow 2)).mul hc_g).sub
       ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((Real.continuous_cos.comp (continuous_apply 3)).pow 2))).mul (hc_dg 5)))
  have hexp2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
    rw [mul_comm Complex.I]; exact Complex.exp_two_pi_mul_I
  have hb3 : ∀ u, H3 (Function.update u 3 (b 3)) = H3 (Function.update u 3 (a 3)) := by
    intro u; simp [H3, a, b]
  have hb4 : ∀ u, H4 (Function.update u 4 (b 4)) = H4 (Function.update u 4 (a 4)) := by
    intro u
    have hhopf : hopf6 (Function.update u 4 (2 * Real.pi)) = hopf6 (Function.update u 4 0) := by
      ext j; fin_cases j <;> simp [hopf6, hexp2pi]
    have he45 : e45 (Function.update u 4 (2 * Real.pi)) = e45 (Function.update u 4 0) := by
      simp [e45, Complex.ofReal_add, mul_add, Complex.exp_add, hexp2pi]
    change (1 / 2 : ℂ) * Complex.I * c01 (Function.update u 4 (2 * Real.pi)) *
        e45 (Function.update u 4 (2 * Real.pi)) *
        ((Real.sin (Function.update u 4 (2 * Real.pi) 3) ^ 2 : ℝ) : ℂ) *
        Φ (hopf6 (Function.update u 4 (2 * Real.pi))) =
      (1 / 2 : ℂ) * Complex.I * c01 (Function.update u 4 0) *
        e45 (Function.update u 4 0) *
        ((Real.sin (Function.update u 4 0 3) ^ 2 : ℝ) : ℂ) *
        Φ (hopf6 (Function.update u 4 0))
    rw [hhopf, he45]
    simp [c01]
  have hb5 : ∀ u, H5 (Function.update u 5 (b 5)) = H5 (Function.update u 5 (a 5)) := by
    intro u
    have hhopf : hopf6 (Function.update u 5 (2 * Real.pi)) = hopf6 (Function.update u 5 0) := by
      ext j; fin_cases j <;> simp [hopf6, hexp2pi]
    have he45 : e45 (Function.update u 5 (2 * Real.pi)) = e45 (Function.update u 5 0) := by
      simp [e45, Complex.ofReal_add, mul_add, Complex.exp_add, hexp2pi]
    change -(1 / 2 : ℂ) * Complex.I * c01 (Function.update u 5 (2 * Real.pi)) *
        e45 (Function.update u 5 (2 * Real.pi)) *
        ((Real.cos (Function.update u 5 (2 * Real.pi) 3) ^ 2 : ℝ) : ℂ) *
        Φ (hopf6 (Function.update u 5 (2 * Real.pi))) =
      -(1 / 2 : ℂ) * Complex.I * c01 (Function.update u 5 0) *
        e45 (Function.update u 5 0) *
        ((Real.cos (Function.update u 5 0 3) ^ 2 : ℝ) : ℂ) *
        Φ (hopf6 (Function.update u 5 0))
    rw [hhopf, he45]
    simp [c01]
  have hint_box : ∀ F : (Fin 6 → ℝ) → ℂ, Continuous F →
      MeasureTheory.IntegrableOn F U_hopf MeasureTheory.volume := by
    intro F hFc
    have hK : IsCompact (Set.univ.pi fun i : Fin 6 => Set.Icc (a i) (b i)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : U_hopf ⊆ Set.univ.pi fun i : Fin 6 => Set.Icc (a i) (b i) := by
      rw [hbox_eq]; intro u hu i _; exact ⟨(hu i).1.le, (hu i).2.le⟩
    exact (hFc.continuousOn.integrableOn_compact hK).mono_set hsub
  have hEqInt : (fun u : Fin 6 → ℝ => (hopfDens u : ℂ) * dbarDeriv V2 Φ (hopf6Sub u).1) =
      fun u => (H3' u + H4' u) + H5' u := funext hsum
  rw [hEqInt,
      MeasureTheory.integral_add (hint_box (fun u => H3' u + H4' u) (hc_H3'.add hc_H4'))
        (hint_box H5' hc_H5'),
      MeasureTheory.integral_add (hint_box H3' hc_H3') (hint_box H4' hc_H4'),
      hbox_eq,
      integral_deriv_update_box a b hab 3 H3 H3' hc_H3 hc_H3' hderiv3 hb3,
      integral_deriv_update_box a b hab 4 H4 H4' hc_H4 hc_H4' hderiv4 hb4,
      integral_deriv_update_box a b hab 5 H5 H5' hc_H5 hc_H5' hderiv5 hb5,
      add_zero, add_zero]

/-- Integration by parts for `dbarDeriv V2` on `(M0, σ0)`: formal adjoint is `-dbarDeriv V2`. -/
lemma integral_dbarDeriv_V2_ibp (ψ : (Fin 4 → ℂ) → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (φ : (Fin 4 → ℂ) → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∫ p : M0, dbarDeriv V2 φ p.1 * ψ p.1 ∂σ0 =
      ∫ p : M0, φ p.1 * (-dbarDeriv V2 ψ p.1) ∂σ0 := by
  have hzero := integral_dbarDeriv_V2_eq_zero (fun z => φ z * ψ z) (contDiff_mul_C hφ hψ)
  have hprod : (fun p : M0 => dbarDeriv V2 (fun z => φ z * ψ z) p.1) =
      fun p : M0 => dbarDeriv V2 φ p.1 * ψ p.1 + φ p.1 * dbarDeriv V2 ψ p.1 := by
    ext p
    exact dbarDeriv_mul V2 (hφ.differentiable (by simp) p.1) (hψ.differentiable (by simp) p.1)
  have : CompactSpace M0 := isCompact_iff_compactSpace.mp isCompactGenericLeviCR_rho0.2.2.1
  have hi1 : MeasureTheory.Integrable (fun p : M0 => dbarDeriv V2 φ p.1 * ψ p.1) σ0 :=
    (((contDiff_dbarDeriv V2 φ V2CLM.contDiff hφ).continuous.mul hψ.continuous).comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : MeasureTheory.Integrable (fun p : M0 => φ p.1 * dbarDeriv V2 ψ p.1) σ0 :=
    ((hφ.continuous.mul (contDiff_dbarDeriv V2 ψ V2CLM.contDiff hψ).continuous).comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hprod, MeasureTheory.integral_add hi1 hi2] at hzero
  have hneg : (∫ p : M0, φ p.1 * (-dbarDeriv V2 ψ p.1) ∂σ0) =
      -(∫ p : M0, φ p.1 * dbarDeriv V2 ψ p.1 ∂σ0) := by
    rw [← MeasureTheory.integral_neg]
    congr 1; ext p; ring
  rw [hneg]
  exact eq_neg_of_add_eq_zero_left hzero

/-- Smooth bump `χ` centered at `3/8` with support in `[1/4, 1/2]` and `χ = 1` on `[5/16, 7/16]`. -/
noncomputable def chiBump : ContDiffBump (3 / 8 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def χ (t : ℝ) : ℝ := chiBump t

lemma contDiff_χ : ContDiff ℝ (⊤ : ℕ∞) χ := chiBump.contDiff
lemma χ_nonneg (t : ℝ) : 0 ≤ χ t := chiBump.nonneg
lemma χ_le_one (t : ℝ) : χ t ≤ 1 := chiBump.le_one

lemma χ_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : χ t = 0 := by
  apply chiBump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  change (1 / 8 : ℝ) ≤ -(t - 3 / 8)
  linarith

lemma χ_eq_zero_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : χ t = 0 := by
  apply chiBump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  change (1 / 8 : ℝ) ≤ t - 3 / 8
  linarith

lemma χ_eq_one_on {t : ℝ} (h1 : 5 / 16 ≤ t) (h2 : t ≤ 7 / 16) : χ t = 1 := by
  apply chiBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |t - 3 / 8| ≤ 1 / 16
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Mean value `c0 = ∫₀¹ χ(t) dt > 0`. -/
noncomputable def c0 : ℝ := ∫ t in (0 : ℝ)..1, χ t

lemma c0_pos : 0 < c0 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable χ MeasureTheory.volume a b :=
    fun a b => contDiff_χ.continuous.intervalIntegrable a b
  have hsplit : c0 = (∫ t in (0 : ℝ)..(5 / 16), χ t) +
      (∫ t in (5 / 16 : ℝ)..(7 / 16), χ t) +
      (∫ t in (7 / 16 : ℝ)..1, χ t) := by
    unfold c0
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (7 / 16)) (hint (7 / 16) 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hint 0 (5 / 16))
          (hint (5 / 16) (7 / 16))]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(5 / 16), χ t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => χ_nonneg t)
  have h3 : 0 ≤ ∫ t in (7 / 16 : ℝ)..1, χ t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => χ_nonneg t)
  have h2 : ∫ t in (5 / 16 : ℝ)..(7 / 16), χ t = 1 / 8 := by
    have hcongr : ∫ t in (5 / 16 : ℝ)..(7 / 16), χ t = ∫ _ in (5 / 16 : ℝ)..(7 / 16), (1 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by norm_num : (5 / 16 : ℝ) ≤ 7 / 16)] at ht
        exact χ_eq_one_on ht.1 ht.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

/-- Primitive `G0(t) = ∫₀ᵗ (χ(s) - c0) ds`. -/
noncomputable def G0 (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (χ s - c0)

lemma hasDerivAt_G0 (t : ℝ) : HasDerivAt G0 (χ t - c0) t := by
  have hc : Continuous (fun s : ℝ => χ s - c0) := contDiff_χ.continuous.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hc.continuousAt

lemma contDiff_G0 : ContDiff ℝ (⊤ : ℕ∞) G0 := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_G0 t).continuousAt)
  | succ k _ =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_G0 t).differentiableAt, by simp, ?_⟩
    have hd : deriv G0 = fun t => χ t - c0 := funext fun t => (hasDerivAt_G0 t).deriv
    rw [hd]
    exact (contDiff_χ.sub contDiff_const).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

lemma G0_eq_of_le {t : ℝ} (ht : t ≤ 1 / 4) : G0 t = -c0 * t := by
  unfold G0
  have hcongr : ∫ s in (0 : ℝ)..t, (χ s - c0) = ∫ _ in (0 : ℝ)..t, (-c0) :=
    intervalIntegral.integral_congr fun s hs => by
      have hsle : s ≤ 1 / 4 := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      rw [χ_eq_zero_of_le hsle, zero_sub]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma G0_eq_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : G0 t = c0 * (1 - t) := by
  unfold G0
  have hc : Continuous (fun s : ℝ => χ s - c0) := contDiff_χ.continuous.sub continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 t)]
  have h01 : ∫ s in (0 : ℝ)..1, (χ s - c0) = 0 := by
    rw [intervalIntegral.integral_sub (contDiff_χ.continuous.intervalIntegrable 0 1)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    change c0 - (1 - 0) * c0 = 0
    ring
  have h1t : ∫ s in (1 : ℝ)..t, (χ s - c0) = ∫ _ in (1 : ℝ)..t, (-c0) :=
    intervalIntegral.integral_congr fun s hs => by
      have hsge : 1 / 2 ≤ s := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      rw [χ_eq_zero_of_ge hsge, zero_sub]
  rw [h01, zero_add, h1t, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Global smooth quotient `F0(t) = G0(t) / (t (1 - t))` satisfying `t (1 - t) F0(t) = G0(t)`. -/
noncomputable def F0 (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then -c0 / (1 - t)
  else if t < 1 / 2 then G0 t / (t * (1 - t))
  else c0 / t

lemma mul_F0_eq_G0 (t : ℝ) : t * (1 - t) * F0 t = G0 t := by
  unfold F0
  split_ifs with h1 h2
  · rw [G0_eq_of_le h1]
    have hne : 1 - t ≠ 0 := by linarith
    field_simp [hne]
  · have hne : t * (1 - t) ≠ 0 := by
      have ht0 : 0 < t := by linarith
      have ht1 : 0 < 1 - t := by linarith
      positivity
    exact mul_div_cancel₀ _ hne
  · have hge : 1 / 2 ≤ t := not_lt.mp h2
    rw [G0_eq_of_ge hge]
    have hne : t ≠ 0 := by linarith
    field_simp [hne]

lemma contDiff_F0 : ContDiff ℝ (⊤ : ℕ∞) F0 := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h1 : t < 1 / 4
  · have hev : F0 =ᶠ[nhds t] fun s => -c0 / (1 - s) := by
      filter_upwards [isOpen_Iio.mem_nhds h1] with s hs
      have hs' : s ≤ 1 / 4 := le_of_lt (show s < 1 / 4 from hs)
      simp only [F0, if_pos hs']
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => -c0 / (1 - s)) t :=
      contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (by linarith)
    exact hcd.congr_of_eventuallyEq hev
  · by_cases h2 : t < 3 / 4
    · have ht_mem : t ∈ Set.Ioo (1 / 8 : ℝ) (3 / 4) := ⟨by linarith, h2⟩
      have hev : F0 =ᶠ[nhds t] fun s => G0 s / (s * (1 - s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
        have hs0 : s ≠ 0 := by linarith [hs.1]
        have hs1 : 1 - s ≠ 0 := by linarith [hs.2]
        have hmul := mul_F0_eq_G0 s
        have hne : s * (1 - s) ≠ 0 := mul_ne_zero hs0 hs1
        exact (eq_div_iff hne).mpr (by linarith [hmul])
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => G0 s / (s * (1 - s))) t :=
        contDiff_G0.contDiffAt.div
          (contDiffAt_id.mul (contDiffAt_const.sub contDiffAt_id))
          (mul_ne_zero (by linarith) (by linarith))
      exact hcd.congr_of_eventuallyEq hev
    · have ht_mem : t ∈ Set.Ioi (1 / 2 : ℝ) := by change (1 / 2 : ℝ) < t; linarith
      have hev : F0 =ᶠ[nhds t] fun s => c0 / s := by
        filter_upwards [isOpen_Ioi.mem_nhds ht_mem] with s hs
        have hle : ¬ s ≤ 1 / 4 := by linarith [show (1 / 2 : ℝ) < s from hs]
        have hlt : ¬ s < 1 / 2 := not_lt.mpr (le_of_lt (show (1 / 2 : ℝ) < s from hs))
        simp only [F0, if_neg hle, if_neg hlt]
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => c0 / s) t :=
        contDiffAt_const.div contDiffAt_id (by linarith)
      exact hcd.congr_of_eventuallyEq hev

lemma deriv_F0_identity (t : ℝ) :
    (1 - 2 * t) * F0 t + t * (1 - t) * deriv F0 t = χ t - c0 := by
  have hF0d : HasDerivAt F0 (deriv F0 t) t :=
    (contDiff_F0.differentiable (by simp) t).hasDerivAt
  have hpoly : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t :=
    hasDerivAt_eq_deriv
      ((hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)))
      (by ring)
  have hprod : HasDerivAt (fun s : ℝ => s * (1 - s) * F0 s)
      ((1 - 2 * t) * F0 t + t * (1 - t) * deriv F0 t) t :=
    hasDerivAt_eq_deriv (hpoly.mul hF0d) (by ring)
  have hEq : (fun s : ℝ => s * (1 - s) * F0 s) = G0 := funext mul_F0_eq_G0
  rw [hEq] at hprod
  exact hprod.unique (hasDerivAt_G0 t)

/-- Smooth test function `ψ_{a,b}(z) = conj(z₀^a z₁^b) * conj(z₂) * conj(z₃) * F0(|z₂|²)`. -/
noncomputable def psiTest (a b : ℕ) (z : Fin 4 → ℂ) : ℂ :=
  starRingEnd ℂ (z 0 ^ a * z 1 ^ b) *
    (starRingEnd ℂ (z 2) * starRingEnd ℂ (z 3) * (F0 (Complex.normSq (z 2)) : ℂ))

lemma contDiff_psiTest (a b : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (psiTest a b) := by
  have hc : ∀ (j : Fin 4) (n : ℕ),
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (starRingEnd ℂ (z j)) ^ n) := by
    intro j n
    have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z j)) :=
      (Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)).contDiff
    induction n with
    | zero => simp only [pow_zero]; exact contDiff_const
    | succ m ihm =>
      have hEq' : (fun z : Fin 4 → ℂ => (starRingEnd ℂ (z j)) ^ (m + 1)) =
          fun z => (starRingEnd ℂ (z j)) ^ m * starRingEnd ℂ (z j) := by
        ext z; rw [pow_succ]
      rw [hEq']; exact contDiff_mul_C ihm hc1
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 0 ^ a * z 1 ^ b)) := by
    have hEq : (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 0 ^ a * z 1 ^ b)) =
        fun z => (starRingEnd ℂ (z 0)) ^ a * (starRingEnd ℂ (z 1)) ^ b := by
      ext z; simp [map_mul, map_pow]
    rw [hEq]; exact contDiff_mul_C (hc 0 a) (hc 1 b)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 2)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 2)).contDiff
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 3)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 3)).contDiff
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (F0 (Complex.normSq (z 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_F0.comp (contDiff_normSq_coord 2))
  exact contDiff_mul_C h1 (contDiff_mul_C (contDiff_mul_C h2 h3) hF)

/-- Key Cartesian identity on `M0`:
`dbarDeriv V2 (psiTest a b) p = conj(p₀^a p₁^b) (χ(|p₂|²) - c0)`. -/
lemma dbarDeriv_V2_psiTest (a b : ℕ) {p : Fin 4 → ℂ} (hp : p ∈ M0) :
    dbarDeriv V2 (psiTest a b) p =
      starRingEnd ℂ (p 0 ^ a * p 1 ^ b) * ((χ (Complex.normSq (p 2)) - c0 : ℝ) : ℂ) := by
  have hc_mon : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 0 ^ a * z 1 ^ b)) := by
    have hc : ∀ (j : Fin 4) (n : ℕ),
        ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (starRingEnd ℂ (z j)) ^ n) := by
      intro j n
      have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z j)) :=
        (Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)).contDiff
      induction n with
      | zero => simp only [pow_zero]; exact contDiff_const
      | succ m ihm =>
        have hEq' : (fun z : Fin 4 → ℂ => (starRingEnd ℂ (z j)) ^ (m + 1)) =
            fun z => (starRingEnd ℂ (z j)) ^ m * starRingEnd ℂ (z j) := by
          ext z; rw [pow_succ]
        rw [hEq']; exact contDiff_mul_C ihm hc1
    have hEq : (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 0 ^ a * z 1 ^ b)) =
        fun z => (starRingEnd ℂ (z 0)) ^ a * (starRingEnd ℂ (z 1)) ^ b := by
      ext z; simp [map_mul, map_pow]
    rw [hEq]; exact contDiff_mul_C (hc 0 a) (hc 1 b)
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 2)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 2)).contDiff
  have hc3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => starRingEnd ℂ (z 3)) :=
    (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) 3)).contDiff
  have hcF : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (F0 (Complex.normSq (z 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_F0.comp (contDiff_normSq_coord 2))
  unfold psiTest
  rw [dbarDeriv_mul V2 (hc_mon.differentiable (by simp) p)
        ((contDiff_mul_C (contDiff_mul_C hc2 hc3) hcF).differentiable (by simp) p),
      dbarDeriv_V2_conj_monomial a b p, zero_mul, zero_add]
  rw [dbarDeriv_mul V2 ((contDiff_mul_C hc2 hc3).differentiable (by simp) p)
        (hcF.differentiable (by simp) p),
      dbarDeriv_mul V2 (hc2.differentiable (by simp) p) (hc3.differentiable (by simp) p),
      dbarDeriv_conj_coord V2 2 p, dbarDeriv_conj_coord V2 3 p,
      dbarDeriv_V2_comp_normSq2
        ((contDiff_F0.differentiable (by simp) (Complex.normSq (p 2))).hasDerivAt)]
  have hv2 : starRingEnd ℂ (V2 p 2) = p 3 := by simp [V2_apply]
  have hv3 : starRingEnd ℂ (V2 p 3) = -p 2 := by simp [V2_apply]
  rw [hv2, hv3]
  have hp3 : Complex.normSq (p 3) = 1 - Complex.normSq (p 2) := by
    have hM := ((mem_M0_iff p).mp hp).2
    linarith
  have hmul2 : p 2 * starRingEnd ℂ (p 2) = (Complex.normSq (p 2) : ℂ) := Complex.mul_conj (p 2)
  have hmul3 : p 3 * starRingEnd ℂ (p 3) = (Complex.normSq (p 3) : ℂ) := Complex.mul_conj (p 3)
  have hinner : (p 3 * starRingEnd ℂ (p 3) + starRingEnd ℂ (p 2) * -p 2) *
      (F0 (Complex.normSq (p 2)) : ℂ) +
      starRingEnd ℂ (p 2) * starRingEnd ℂ (p 3) *
        (((deriv F0 (Complex.normSq (p 2)) : ℝ) : ℂ) * p 2 * p 3) =
      ((χ (Complex.normSq (p 2)) - c0 : ℝ) : ℂ) := by
    have hrearr : (p 3 * starRingEnd ℂ (p 3) + starRingEnd ℂ (p 2) * -p 2) *
        (F0 (Complex.normSq (p 2)) : ℂ) +
        starRingEnd ℂ (p 2) * starRingEnd ℂ (p 3) *
          (((deriv F0 (Complex.normSq (p 2)) : ℝ) : ℂ) * p 2 * p 3) =
        (p 3 * starRingEnd ℂ (p 3) - p 2 * starRingEnd ℂ (p 2)) *
          (F0 (Complex.normSq (p 2)) : ℂ) +
        (p 2 * starRingEnd ℂ (p 2)) * (p 3 * starRingEnd ℂ (p 3)) *
          ((deriv F0 (Complex.normSq (p 2)) : ℝ) : ℂ) := by ring
    rw [hrearr, hmul2, hmul3, hp3]
    have hid := congrArg (fun r : ℝ => (r : ℂ)) (deriv_F0_identity (Complex.normSq (p 2)))
    push_cast at hid ⊢
    linear_combination hid
  rw [hinner]

/-! ### Module 4: Hardy Space, Szegő Projection `S0`, and Dominated Convergence Contradiction -/

instance : CompactSpace M0 :=
  isCompact_iff_compactSpace.mp isCompactGenericLeviCR_rho0.2.2.1

lemma memLp_of_continuous (F : (Fin 4 → ℂ) → ℂ) (hF : Continuous F) :
    MeasureTheory.MemLp (fun p : M0 => F p.1) 2 σ0 := by
  have hc : Continuous (fun p : M0 => F p.1) := hF.comp continuous_subtype_val
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MeasureTheory.MemLp.of_bound hc.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p => hC p (Set.mem_univ p))

noncomputable def contToLp (F : (Fin 4 → ℂ) → ℂ) (hF : Continuous F) :
    MeasureTheory.Lp ℂ 2 σ0 :=
  (memLp_of_continuous F hF).toLp (fun p : M0 => F p.1)

lemma contToLp_coeFn (F : (Fin 4 → ℂ) → ℂ) (hF : Continuous F) :
    (contToLp F hF : M0 → ℂ) =ᵐ[σ0] fun p : M0 => F p.1 :=
  MeasureTheory.MemLp.coeFn_toLp _

/-- Express test-function pairing as a Hilbert inner product in `Lp ℂ 2 σ0`. -/
lemma inner_conj_contToLp (ψStar : (Fin 4 → ℂ) → ℂ) (hψ : Continuous ψStar)
    (f : MeasureTheory.Lp ℂ 2 σ0) :
    @inner ℂ _ _ (contToLp (fun z => starRingEnd ℂ (ψStar z))
        (Complex.continuous_conj.comp hψ)) f =
      ∫ p : M0, (f : M0 → ℂ) p * ψStar p.1 ∂σ0 := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [contToLp_coeFn (fun z => starRingEnd ℂ (ψStar z))
      (Complex.continuous_conj.comp hψ)] with p hp
  rw [hp, RCLike.inner_apply, Complex.conj_conj]

/-- Closed Hardy subspace `H²(M0, σ0)` of distributional CR `L²` functions. -/
def hardySubspace : Submodule ℂ (MeasureTheory.Lp ℂ 2 σ0) where
  carrier := {f | IsDistributionalCR rho0 σ0 f}
  zero_mem' := by
    intro V _ ψ ψStar _ hψS _
    rw [← inner_conj_contToLp ψStar hψS.continuous 0, inner_zero_right]
  add_mem' := by
    intro f g hf hg V hV ψ ψStar hψ hψS hibp
    rw [← inner_conj_contToLp ψStar hψS.continuous (f + g), inner_add_right,
        inner_conj_contToLp ψStar hψS.continuous f,
        inner_conj_contToLp ψStar hψS.continuous g,
        hf V hV ψ ψStar hψ hψS hibp, hg V hV ψ ψStar hψ hψS hibp, add_zero]
  smul_mem' := by
    intro c f hf V hV ψ ψStar hψ hψS hibp
    rw [← inner_conj_contToLp ψStar hψS.continuous (c • f), inner_smul_right,
        inner_conj_contToLp ψStar hψS.continuous f,
        hf V hV ψ ψStar hψ hψS hibp, mul_zero]

lemma isClosed_hardySubspace : IsClosed (hardySubspace : Set (MeasureTheory.Lp ℂ 2 σ0)) := by
  have hEq : (hardySubspace : Set (MeasureTheory.Lp ℂ 2 σ0)) =
      ⋂ (V : (Fin 4 → ℂ) → (Fin 4 → ℂ)) (_ : IsSmoothCRField rho0 V)
        (ψ : (Fin 4 → ℂ) → ℂ) (ψStar : (Fin 4 → ℂ) → ℂ)
        (_ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψS : ContDiff ℝ (⊤ : ℕ∞) ψStar)
        (_ : ∀ φ : (Fin 4 → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ →
          ∫ p : M0, dbarDeriv V φ p.1 * ψ p.1 ∂σ0 = ∫ p : M0, φ p.1 * ψStar p.1 ∂σ0),
        (innerSL ℂ (contToLp (fun z => starRingEnd ℂ (ψStar z))
          (Complex.continuous_conj.comp hψS.continuous))) ⁻¹' {(0 : ℂ)} := by
    ext f
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      innerSL_apply_apply]
    constructor
    · intro hf V hV ψ ψStar hψ hψS hibp
      rw [inner_conj_contToLp ψStar hψS.continuous f]
      exact hf V hV ψ ψStar hψ hψS hibp
    · intro hf V hV ψ ψStar hψ hψS hibp
      rw [← inner_conj_contToLp ψStar hψS.continuous f]
      exact hf V hV ψ ψStar hψ hψS hibp
  rw [hEq]
  refine isClosed_iInter fun V => isClosed_iInter fun _ =>
    isClosed_iInter fun ψ => isClosed_iInter fun ψStar =>
    isClosed_iInter fun _ => isClosed_iInter fun hψS => isClosed_iInter fun _ => ?_
  exact isClosed_singleton.preimage (innerSL ℂ _).continuous

instance : CompleteSpace hardySubspace :=
  isClosed_hardySubspace.completeSpace_coe

/-- The orthogonal Szegő projection `S0 : L²(M0, σ0) →L[ℂ] L²(M0, σ0)` onto `hardySubspace`. -/
noncomputable def S0 : MeasureTheory.Lp ℂ 2 σ0 →L[ℂ] MeasureTheory.Lp ℂ 2 σ0 :=
  hardySubspace.starProjection

lemma isSzegoProjection_S0 : IsSzegoProjection rho0 σ0 S0 := by
  refine ⟨fun f => hardySubspace.starProjection_apply_mem f, fun f h hh => ?_⟩
  have horth : f - S0 f ∈ hardySubspaceᗮ := hardySubspace.sub_starProjection_mem_orthogonal f
  rw [Submodule.mem_orthogonal] at horth
  exact inner_eq_zero_symm.mp (horth h hh)

/-- Smooth test inputs `fAB a b z = z₀^a z₁^b χ(|z₂|²)` and targets `hAB a b z = c0 z₀^a z₁^b`. -/
noncomputable def fAB (a b : ℕ) (z : Fin 4 → ℂ) : ℂ :=
  z 0 ^ a * z 1 ^ b * (χ (Complex.normSq (z 2)) : ℂ)

noncomputable def hAB (a b : ℕ) (z : Fin 4 → ℂ) : ℂ :=
  (c0 : ℂ) * (z 0 ^ a * z 1 ^ b)

lemma contDiff_monomial_C (a b : ℕ) :
    ContDiff ℂ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => z 0 ^ a * z 1 ^ b) :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).contDiff).pow a).mul
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1).contDiff).pow b)

lemma contDiff_hAB (a b : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (hAB a b) := by
  have hc : ContDiff ℂ (⊤ : ℕ∞) (hAB a b) := contDiff_const.mul (contDiff_monomial_C a b)
  exact hc.restrict_scalars ℝ

lemma contDiff_fAB (a b : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fAB a b) := by
  have hm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => z 0 ^ a * z 1 ^ b) :=
    (contDiff_monomial_C a b).restrict_scalars ℝ
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 4 → ℂ => (χ (Complex.normSq (z 2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_χ.comp (contDiff_normSq_coord 2))
  exact contDiff_mul_C hm hchi

lemma hAB_mem_hardy (a b : ℕ) :
    contToLp (hAB a b) (contDiff_hAB a b).continuous ∈ hardySubspace := by
  intro V _ ψ ψStar _ _ hibp
  have hcongr : (∫ p : M0, (contToLp (hAB a b) (contDiff_hAB a b).continuous : M0 → ℂ) p *
      ψStar p.1 ∂σ0) = ∫ p : M0, hAB a b p.1 * ψStar p.1 ∂σ0 := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [contToLp_coeFn (hAB a b) (contDiff_hAB a b).continuous] with p hp
    rw [hp]
  rw [hcongr, ← hibp (hAB a b) (contDiff_hAB a b)]
  have hhol : ∀ p : M0, dbarDeriv V (hAB a b) p.1 = 0 := by
    intro p
    have hd : DifferentiableAt ℂ (hAB a b) p.1 :=
      (contDiff_const.mul (contDiff_monomial_C a b)).differentiable (by simp) p.1
    exact dbarDeriv_holomorphic V hd
  simp [hhol]

lemma fAB_sub_hAB_mem_orth (a b : ℕ) :
    contToLp (fAB a b) (contDiff_fAB a b).continuous -
      contToLp (hAB a b) (contDiff_hAB a b).continuous ∈ hardySubspaceᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [inner_eq_zero_symm, MeasureTheory.L2.inner_def]
  have hψS : ContDiff ℝ (⊤ : ℕ∞) (fun z => -dbarDeriv V2 (psiTest a b) z) :=
    (contDiff_dbarDeriv V2 (psiTest a b) V2CLM.contDiff (contDiff_psiTest a b)).neg
  have hzero := hu V2 isSmoothCRField_V2 (psiTest a b) (fun z => -dbarDeriv V2 (psiTest a b) z)
    (contDiff_psiTest a b) hψS (integral_dbarDeriv_V2_ibp (psiTest a b) (contDiff_psiTest a b))
  have hpos : (∫ p : M0, (u : M0 → ℂ) p * dbarDeriv V2 (psiTest a b) p.1 ∂σ0) = 0 := by
    have hneg : (∫ p : M0, (u : M0 → ℂ) p * (-dbarDeriv V2 (psiTest a b) p.1) ∂σ0) =
        -(∫ p : M0, (u : M0 → ℂ) p * dbarDeriv V2 (psiTest a b) p.1 ∂σ0) := by
      rw [← MeasureTheory.integral_neg]; congr 1; ext p; ring
    rw [hneg] at hzero
    exact neg_eq_zero.mp hzero
  rw [← hpos]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_sub (contToLp (fAB a b) (contDiff_fAB a b).continuous)
      (contToLp (hAB a b) (contDiff_hAB a b).continuous),
    contToLp_coeFn (fAB a b) (contDiff_fAB a b).continuous,
    contToLp_coeFn (hAB a b) (contDiff_hAB a b).continuous] with p hsub hf hh
  rw [hsub, Pi.sub_apply, hf, hh, RCLike.inner_apply, dbarDeriv_V2_psiTest a b p.2]
  simp only [fAB, hAB, map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

lemma S0_fAB (a b : ℕ) :
    S0 (contToLp (fAB a b) (contDiff_fAB a b).continuous) =
      contToLp (hAB a b) (contDiff_hAB a b).continuous := by
  let f := contToLp (fAB a b) (contDiff_fAB a b).continuous
  let h := contToLp (hAB a b) (contDiff_hAB a b).continuous
  have hd_mem : S0 f - h ∈ hardySubspace :=
    hardySubspace.sub_mem (isSzegoProjection_S0.1 f) (hAB_mem_hardy a b)
  have horth := fAB_sub_hAB_mem_orth a b
  rw [Submodule.mem_orthogonal] at horth
  have h1 : @inner ℂ _ _ (f - h) (S0 f - h) = 0 :=
    inner_eq_zero_symm.mp (horth (S0 f - h) hd_mem)
  have h2 : @inner ℂ _ _ (f - S0 f) (S0 f - h) = 0 :=
    isSzegoProjection_S0.2 f (S0 f - h) hd_mem
  have hself : @inner ℂ _ _ (S0 f - h) (S0 f - h) = 0 := by
    have hsplit : S0 f - h = (f - h) - (f - S0 f) := by abel
    calc @inner ℂ _ _ (S0 f - h) (S0 f - h)
        = @inner ℂ _ _ ((f - h) - (f - S0 f)) (S0 f - h) := by rw [hsplit]
      _ = @inner ℂ _ _ (f - h) (S0 f - h) - @inner ℂ _ _ (f - S0 f) (S0 f - h) :=
          inner_sub_left _ _ _
      _ = 0 := by rw [h1, h2, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- Main contradiction: `S0` is NOT an off-diagonal integral operator on `(M0, σ0)`. -/
lemma not_isOffDiagonalIntegralOp_S0 : ¬ IsOffDiagonalIntegralOp σ0 S0 := by
  rintro ⟨K, hK⟩
  let U_tgt : Set M0 := {p : M0 | (3 / 4 : ℝ) < Complex.normSq (p.1 2)}
  have hU_open : IsOpen U_tgt :=
    isOpen_lt continuous_const (Complex.continuous_normSq.comp
      ((continuous_apply 2).comp continuous_subtype_val))
  have hU_disj : ∀ a b : ℕ, Disjoint U_tgt (tsupport fun p : M0 => fAB a b p.1) := by
    intro a b
    have hclosed : IsClosed {p : M0 | Complex.normSq (p.1 2) ≤ (1 / 2 : ℝ)} :=
      isClosed_le (Complex.continuous_normSq.comp
        ((continuous_apply 2).comp continuous_subtype_val)) continuous_const
    have hsupp : Function.support (fun p : M0 => fAB a b p.1) ⊆
        {p : M0 | Complex.normSq (p.1 2) ≤ (1 / 2 : ℝ)} := by
      intro p hp
      by_contra hgt
      have hge : (1 / 2 : ℝ) ≤ Complex.normSq (p.1 2) := le_of_not_ge hgt
      apply hp
      simp [fAB, χ_eq_zero_of_ge hge]
    have htsupp : tsupport (fun p : M0 => fAB a b p.1) ⊆
        {p : M0 | Complex.normSq (p.1 2) ≤ (1 / 2 : ℝ)} :=
      closure_minimal hsupp hclosed
    refine Set.disjoint_left.mpr fun p hpU hpT => ?_
    have hle : Complex.normSq (p.1 2) ≤ 1 / 2 := htsupp hpT
    have hgt : (3 / 4 : ℝ) < Complex.normSq (p.1 2) := hpU
    linarith
  have hae_each : ∀ ab : ℕ × ℕ,
      ∀ᵐ x ∂(σ0.restrict U_tgt),
        MeasureTheory.Integrable (fun y : M0 => K x y * fAB ab.1 ab.2 y.1) σ0 ∧
        hAB ab.1 ab.2 x.1 = ∫ y : M0, K x y * fAB ab.1 ab.2 y.1 ∂σ0 := by
    intro ⟨a, b⟩
    have h1 := hK (fAB a b) (contDiff_fAB a b)
      (contToLp (fAB a b) (contDiff_fAB a b).continuous)
      (contToLp_coeFn (fAB a b) (contDiff_fAB a b).continuous)
      U_tgt hU_open (hU_disj a b)
    have h2 : ∀ᵐ x ∂(σ0.restrict U_tgt),
        (S0 (contToLp (fAB a b) (contDiff_fAB a b).continuous) : M0 → ℂ) x = hAB a b x.1 := by
      rw [S0_fAB a b]
      exact MeasureTheory.ae_restrict_of_ae (contToLp_coeFn (hAB a b) (contDiff_hAB a b).continuous)
    filter_upwards [h1, h2] with x ⟨hint, heq⟩ hSx
    exact ⟨hint, hSx.symm.trans heq⟩
  have hae_all : ∀ᵐ x ∂(σ0.restrict U_tgt), ∀ ab : ℕ × ℕ,
      MeasureTheory.Integrable (fun y : M0 => K x y * fAB ab.1 ab.2 y.1) σ0 ∧
      hAB ab.1 ab.2 x.1 = ∫ y : M0, K x y * fAB ab.1 ab.2 y.1 ∂σ0 :=
    MeasureTheory.ae_all_iff.mpr hae_each
  have hne : σ0.restrict U_tgt ≠ 0 := by
    intro h0
    have hU0 : σ0 U_tgt = 0 := by
      have := congrArg (fun μ : MeasureTheory.Measure M0 => μ Set.univ) h0
      simpa [MeasureTheory.Measure.restrict_apply_univ] using this
    exact σ0_target_pos.ne' hU0
  have : Filter.NeBot (MeasureTheory.ae (σ0.restrict U_tgt)) :=
    MeasureTheory.ae_neBot.mpr hne
  obtain ⟨p0, hp0⟩ := hae_all.exists
  let w : M0 → ℂ := fun y => K p0 y * (χ (Complex.normSq (y.1 2)) : ℂ)
  have hw_int : MeasureTheory.Integrable w σ0 := by
    have h00 := (hp0 (0, 0)).1
    simpa [w, fAB] using h00
  let P : M0 → ℂ := fun y =>
    ((1 : ℂ) + y.1 0 * starRingEnd ℂ (p0.1 0) + y.1 1 * starRingEnd ℂ (p0.1 1)) / 2
  have hP_p0 : P p0 = 1 := by
    dsimp only [P]
    rw [Complex.mul_conj, Complex.mul_conj, add_assoc, ← Complex.ofReal_add,
        ((mem_M0_iff p0.1).mp p0.2).1]
    norm_num
  have hP_normSq : ∀ y : M0,
      4 * Complex.normSq (P y) ≤
        4 - (Complex.normSq (y.1 0 - p0.1 0) + Complex.normSq (y.1 1 - p0.1 1)) := by
    intro y
    let q : ℂ := y.1 0 * starRingEnd ℂ (p0.1 0) + y.1 1 * starRingEnd ℂ (p0.1 1)
    have hlag : Complex.normSq (y.1 0 * p0.1 1 - y.1 1 * p0.1 0) + Complex.normSq q = 1 := by
      have hy := ((mem_M0_iff y.1).mp y.2).1
      have hp := ((mem_M0_iff p0.1).mp p0.2).1
      have hid : Complex.normSq (y.1 0 * p0.1 1 - y.1 1 * p0.1 0) + Complex.normSq q =
          (Complex.normSq (y.1 0) + Complex.normSq (y.1 1)) *
          (Complex.normSq (p0.1 0) + Complex.normSq (p0.1 1)) := by
        dsimp only [q]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hid, hy, hp, one_mul]
    have hq_le : Complex.normSq q ≤ 1 := by
      linarith [Complex.normSq_nonneg (y.1 0 * p0.1 1 - y.1 1 * p0.1 0)]
    have hdist : Complex.normSq (y.1 0 - p0.1 0) + Complex.normSq (y.1 1 - p0.1 1) =
        2 - 2 * q.re := by
      have hy := ((mem_M0_iff y.1).mp y.2).1
      have hp := ((mem_M0_iff p0.1).mp p0.2).1
      have hid : Complex.normSq (y.1 0 - p0.1 0) + Complex.normSq (y.1 1 - p0.1 1) =
          (Complex.normSq (y.1 0) + Complex.normSq (y.1 1)) +
          (Complex.normSq (p0.1 0) + Complex.normSq (p0.1 1)) - 2 * q.re := by
        dsimp only [q]
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hid, hy, hp]; ring
    have h4P : 4 * Complex.normSq (P y) = 1 + 2 * q.re + Complex.normSq q := by
      have hPy : P y = ((1 : ℂ) + q) / 2 := by dsimp only [P, q]; ring
      rw [hPy, Complex.normSq_div]
      have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
      rw [h2, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    linarith
  have hP_le : ∀ y : M0, ‖P y‖ ≤ 1 := by
    intro y
    have hsq : ‖P y‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith [hP_normSq y, Complex.normSq_nonneg (y.1 0 - p0.1 0),
                Complex.normSq_nonneg (y.1 1 - p0.1 1)]
    nlinarith [norm_nonneg (P y)]
  have hP_lt : ∀ y : M0, ¬ (y.1 0 = p0.1 0 ∧ y.1 1 = p0.1 1) → ‖P y‖ < 1 := by
    intro y hne'
    have hpos : 0 < Complex.normSq (y.1 0 - p0.1 0) + Complex.normSq (y.1 1 - p0.1 1) := by
      by_cases h0 : y.1 0 = p0.1 0
      · have h1 : y.1 1 - p0.1 1 ≠ 0 := sub_ne_zero.mpr (fun h1 => hne' ⟨h0, h1⟩)
        have : 0 < Complex.normSq (y.1 1 - p0.1 1) := Complex.normSq_pos.mpr h1
        linarith [Complex.normSq_nonneg (y.1 0 - p0.1 0)]
      · have h0' : y.1 0 - p0.1 0 ≠ 0 := sub_ne_zero.mpr h0
        have : 0 < Complex.normSq (y.1 0 - p0.1 0) := Complex.normSq_pos.mpr h0'
        linarith [Complex.normSq_nonneg (y.1 1 - p0.1 1)]
    have hsq : ‖P y‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith [hP_normSq y]
    nlinarith [norm_nonneg (P y)]
  let coeff : ℕ → ℕ → ℕ → ℂ := fun m i j =>
    (1 / 2 : ℂ) ^ m * (Nat.choose m i : ℂ) * (Nat.choose i j : ℂ) *
      (starRingEnd ℂ (p0.1 0)) ^ j * (starRingEnd ℂ (p0.1 1)) ^ (i - j)
  have hP_expand : ∀ (m : ℕ) (y : M0),
      (P y) ^ m = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
        coeff m i j * (y.1 0 ^ j * y.1 1 ^ (i - j)) := by
    intro m y
    have h1 : P y = (1 / 2 : ℂ) *
        ((y.1 0 * starRingEnd ℂ (p0.1 0) + y.1 1 * starRingEnd ℂ (p0.1 1)) + 1) := by
      dsimp only [P]; ring
    rw [h1, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow]
    dsimp only [coeff]
    ring
  have hint_Pm : ∀ m : ℕ, MeasureTheory.Integrable (fun y : M0 => w y * (P y) ^ m) σ0 := by
    intro m
    have hEq : (fun y : M0 => w y * (P y) ^ m) =
        fun y => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
          coeff m i j * (K p0 y * fAB j (i - j) y.1) := by
      ext y
      rw [hP_expand m y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w, fAB]; ring
    rw [hEq]
    refine MeasureTheory.integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ =>
        ((hp0 (j, i - j)).1).const_mul (coeff m i j)
  have hval_Pm : ∀ m : ℕ, ∫ y : M0, w y * (P y) ^ m ∂σ0 = (c0 : ℂ) := by
    intro m
    have hEq : (fun y : M0 => w y * (P y) ^ m) =
        fun y => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
          coeff m i j * (K p0 y * fAB j (i - j) y.1) := by
      ext y
      rw [hP_expand m y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w, fAB]; ring
    rw [hEq, MeasureTheory.integral_finsetSum _ (fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ =>
        ((hp0 (j, i - j)).1).const_mul (coeff m i j))]
    have hsum_eq : (∑ i ∈ Finset.range (m + 1),
        ∫ y : M0, (∑ j ∈ Finset.range (i + 1),
          coeff m i j * (K p0 y * fAB j (i - j) y.1)) ∂σ0) =
        (c0 : ℂ) * (P p0) ^ m := by
      rw [hP_expand m p0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ (fun j _ =>
            ((hp0 (j, i - j)).1).const_mul (coeff m i j)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_const_mul, ← (hp0 (j, i - j)).2]
      dsimp only [hAB]; ring
    rw [hsum_eq, hP_p0, one_pow, mul_one]
  have hae_lim : ∀ᵐ y ∂σ0,
      Filter.Tendsto (fun m : ℕ => w y * (P y) ^ m) Filter.atTop (nhds 0) := by
    have hcompl : ∀ᵐ y ∂σ0, ¬ (y.1 0 = p0.1 0 ∧ y.1 1 = p0.1 1) := by
      rw [MeasureTheory.ae_iff]
      simpa using σ0_fiber_zero (p0.1 0) (p0.1 1)
    filter_upwards [hcompl] with y hy
    have hpow : Filter.Tendsto (fun m : ℕ => (P y) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hP_lt y hy)
    simpa using hpow.const_mul (w y)
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun y : M0 => ‖w y‖)
    (fun m => (hint_Pm m).aestronglyMeasurable) hw_int.norm
    (fun m => Filter.Eventually.of_forall fun y => by
      rw [norm_mul, norm_pow]
      have hpow_le : ‖P y‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (hP_le y)
      nlinarith [norm_nonneg (w y)])
    hae_lim
  simp only [hval_Pm, MeasureTheory.integral_zero] at hdct
  have hc0_eq : (c0 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds hdct
  have hc0_real : c0 = 0 := Complex.ofReal_eq_zero.mp hc0_eq
  linarith [c0_pos]

/-- Complete disproof of the affirmative statement. -/
lemma disproof_main :
    ¬ (∀ (N k : ℕ), 1 < k → k < N →
      ∀ (ρ : (Fin N → ℂ) → (Fin k → ℝ)),
        IsCompactGenericLeviCR ρ →
      ∀ (σ : Measure (submanifold ρ)),
        IsEuclideanSurfaceMeasure ρ σ →
      ∀ (S : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ),
        IsSzegoProjection ρ σ S →
        IsOffDiagonalIntegralOp σ S) := by
  intro hmain
  exact not_isOffDiagonalIntegralOp_S0
    (hmain 4 2 (by omega) (by omega) rho0 isCompactGenericLeviCR_rho0
      σ0 isEuclideanSurfaceMeasure_σ0 S0 isSzegoProjection_S0)

end MO151909Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151909.main) := by
  exact MO151909Proof.disproof_main
