-- SPDX-License-Identifier: Apache-2.0
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

/-!
Conductor normalization for the Mellin model in rational weak BSD.

Absolute convergence, the elliptic Fourier coefficients, and the Fricke
symmetry supply the corrected H1 of the logarithmic-moment reduction.
The agreement with the Euler Dirichlet series takes place on
`Re(s) > 3/2`.

This file uses the version of R2.H1 from PR #121256. Its summability
input is the accepted theorem in
`proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean`.
The existence of the cusp form with the specified coefficients and Fricke
eigenvalue is the remaining modularity input.
-/

open Asymptotics Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

namespace LeftToSolve.BSD

private abbrev levelGroup (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private theorem fourier_param_on_imaginary_axis (y : ℝ) :
    Function.Periodic.qParam 1 (I * (y : ℂ)) = (Real.exp (-(2 * Real.pi * y)) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  simp only [div_one]
  linear_combination (2 * (Real.pi : ℂ) * y) * Complex.I_sq

private theorem imag_eq_zero_of_elliptic_coefficients
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm (levelGroup N) 2)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {y : ℝ} (hy : 0 < y) : (f (ofComplex (I * (y : ℂ)))).im = 0 := by
  have hPeriod : (1 : ℝ) ∈ (levelGroup N).strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 N]
    exact (levelGroup N).strictWidthInfty_mem_strictPeriods
  have hSum := ModularForm.hasSum_qExpansion f one_pos hPeriod (ofComplex (I * (y : ℂ)))
  have hOfComplex : (↑(ofComplex (I * (y : ℂ))) : ℂ) = I * (y : ℂ) :=
    by rw [ofComplex_apply_of_im_pos (show 0 < (I * (y : ℂ)).im by simpa using hy)]
  have hIm := Complex.imCLM.hasSum hSum
  simp only [Complex.imCLM_apply, hOfComplex,
    fourier_param_on_imaginary_axis] at hIm
  have hTerms : ∀ n : ℕ,
      ((qExpansion 1 f).coeff n * (↑(Real.exp (-(2 * Real.pi * y))) : ℂ) ^ n).im = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [CuspFormClass.qExpansion_coeff_zero f one_pos hPeriod]
    · rw [hCoeff n hn, ← Complex.ofReal_pow]
      simp only [Complex.mul_im, Complex.intCast_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  simp_rw [hTerms] at hIm
  simpa using hIm.tsum_eq.symm

/-- The inverse-square-root change of variables supplies the conductor factor. -/
theorem conductor_factor_of_rescaling (N : ℕ) (hN : 0 < N) (s : ℂ) :
    (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) ^ (-s) =
      Complex.exp (Complex.log (N : ℂ) * (s / 2)) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < (Real.sqrt (N : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 hNreal)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
    ← Complex.ofReal_log hc.le, Real.log_inv, Real.log_sqrt hNreal.le]
  push_cast
  congr 1
  ring

private theorem gamma_factor_ne_zero {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)))
    (Complex.Gamma_ne_zero_of_re_pos hs)

/-- The conductor-normalized imaginary-axis restriction of the elliptic modular
form is a real self-dual Mellin kernel, with the exact elliptic completion on the
half-plane where the Dirichlet series converges. The Fricke symmetry is stated
in its imaginary-axis form. -/
theorem real_selfDual_mellin_of_cuspForm
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) (hN : 0 < N) (f : CuspForm (levelGroup N) 2) (ε : ℂ) (hε : ε ≠ 0)
    (hSum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) s)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hFricke : ∀ t : ℝ, 0 < t →
      f (ofComplex (I * ↑((Real.sqrt (N : ℝ))⁻¹ * (1 / t)))) =
        (ε * (t : ℂ) ^ 2) * f (ofComplex (I * ↑((Real.sqrt (N : ℝ))⁻¹ * t)))) :
    ∃ P : WeakFEPair ℂ,
      IsStrongFEPair P ∧ P.k = 2 ∧ P.g = P.f ∧
      (∀ s : ℂ, 3 / 2 < s.re →
        P.Λ s = (Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
          (Complex.Gammaℂ s / 2)) * E.LSeries s) ∧
      (∀ t : ℝ, 0 < t → (P.f t).im = 0) ∧ P.ε = ε ∧
      P.f = (fun t : ℝ ↦ f (ofComplex (I * ↑((Real.sqrt (N : ℝ))⁻¹ * t)))) := by
  let : NeZero N := ⟨hN.ne'⟩
  let c : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hN))
  let G : ℝ → ℂ := fun t ↦ f (ofComplex (I * (t : ℂ)))
  let F : ℝ → ℂ := fun t ↦ G (c * t)
  have hContinuousG : ContinuousOn G (Ioi 0) := by dsimp [G]; fun_prop
  have hInt : LocallyIntegrableOn F (Ioi 0) := by
    refine (hContinuousG.comp (by fun_prop) ?_).locallyIntegrableOn measurableSet_Ioi
    intro t ht
    exact mul_pos hc ht
  have hTop (r : ℝ) : F =O[atTop] fun t ↦ t ^ r := by
    have hDecay : G =O[atTop] fun t ↦ t ^ r := by
      have h := (ModularForm.weakFEPair (two_pos : (0 : ℤ) < 2) f).hf_top r
      rw [(CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) f).hf₀] at h
      simpa [G] using h
    have hScaled := hDecay.comp_tendsto ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
    have hPower : (fun t : ℝ ↦ (c * t) ^ r) =ᶠ[atTop] fun t ↦ c ^ r * t ^ r := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact Real.mul_rpow hc.le ht
    exact hScaled.trans (hPower.isBigO.trans ((isBigO_refl (fun t : ℝ ↦ t ^ r) atTop).const_mul_left _))
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := 2
      ε := ε
      f₀ := 0
      g₀ := 0
      hf_int := hInt
      hg_int := hInt
      hk := two_pos
      hε := hε
      h_feq := by
        intro t ht
        simpa [F, G, c, Real.rpow_natCast, smul_eq_mul] using hFricke t ht
      hf_top := fun r ↦ by simpa using hTop r
      hg_top := fun r ↦ by simpa using hTop r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨P, hP, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · intro s hs
    have hWidth : (levelGroup N).strictWidthInfty = 1 :=
      CongruenceSubgroup.strictWidthInfty_Gamma0 N
    have hL : ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s :=
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.eq_LSeries_of_summable
        hSum (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f)
        (fun _ hz ↦ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
          hWidth f _ hCoeff hz) hs
    have hCompleted : ModularForm.Λ (two_pos : (0 : ℤ) < 2) f s =
        (Complex.Gammaℂ s / 2) * ModularForm.L (two_pos : (0 : ℤ) < 2) f s := by
      rw [ModularForm.L]
      field_simp [gamma_factor_ne_zero (by linarith : 0 < s.re)]
    rw [hP.Λ_eq]
    change mellin (fun t : ℝ ↦ G (c * t)) s = _
    rw [mellin_comp_mul_left G s hc, smul_eq_mul, show (↑c : ℂ) ^ (-s) = _ from
      conductor_factor_of_rescaling N hN s, ← show ModularForm.Λ (two_pos : (0 : ℤ) < 2) f = mellin G from
        CuspForm.Λ_eq_mellin (two_pos : (0 : ℤ) < 2) f, hCompleted, hL, mul_assoc]
  · intro t ht
    exact imag_eq_zero_of_elliptic_coefficients E N f hCoeff (mul_pos hc ht)

/-- The Fricke matrix at a positive level. -/
noncomputable def frickeMatrix (N : ℕ) (hN : 0 < N) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; (N : ℝ), 0] (by
    simpa [Matrix.det_fin_two] using (show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne'))

/-- The weight-two Fricke eigenvalue is the negative of the Mellin root number. -/
theorem fricke_imaginary_axis
    (N : ℕ) (hN : 0 < N) (f : ℍ → ℂ) (eigenvalue : ℂ)
    (hEigen : f ∣[(2 : ℤ)] frickeMatrix N hN = eigenvalue • f) {t : ℝ} (ht : 0 < t) :
    f (ofComplex (I * ↑((Real.sqrt (N : ℝ))⁻¹ * (1 / t)))) =
      (-eigenvalue * (t : ℂ) ^ 2) * f (ofComplex (I * ↑((Real.sqrt (N : ℝ))⁻¹ * t))) := by
  let c : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 hNr)
  have hSquareR : (N : ℝ) * c ^ 2 = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hNr.le, mul_inv_cancel₀ hNr.ne']
  have hSquare : (N : ℂ) * (c : ℂ) ^ 2 = 1 := by exact_mod_cast hSquareR
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let W := frickeMatrix N hN
  have hDet : W.det.val = (N : ℝ) := by
    simp [W, frickeMatrix, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hDetPos : 0 < W.det.val := by rw [hDet]; exact hNr
  let z := ofComplex (I * ↑(c * t))
  let zi := ofComplex (I * ↑(c * (1 / t)))
  have hOfComplex (y : ℝ) (hy : 0 < y) :
      ((ofComplex (I * (y : ℂ)) : ℍ) : ℂ) = I * (y : ℂ) := by
    rw [ofComplex_apply_of_im_pos (show 0 < (I * (y : ℂ)).im by simpa using hy)]
  have hz : (z : ℂ) = I * ↑(c * t) := hOfComplex _ (mul_pos hc ht)
  have hzi : (zi : ℂ) = I * ↑(c * (1 / t)) := hOfComplex _ (mul_pos hc (one_div_pos.mpr ht))
  have hNum : num W z = -1 := by simp [num, W, frickeMatrix]
  have hDen : denom W z = (N : ℂ) * (I * ((c : ℂ) * (t : ℂ))) := by
    simp [denom, W, frickeMatrix, hz]
  have hAction : W • z = zi := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hDetPos, hNum, hzi]
    apply (div_eq_iff (denom_ne_zero W z)).2
    rw [hDen]
    push_cast
    calc
      (-1 : ℂ) = (I * (c : ℂ)) * ((N : ℂ) * I * (c : ℂ)) := by
        linear_combination -((N : ℂ) * (c : ℂ) ^ 2) * Complex.I_sq + hSquare
      _ = I * ((c : ℂ) * (1 / (t : ℂ))) * ((N : ℂ) * (I * ((c : ℂ) * (t : ℂ)))) := by
        field_simp [ht']
  have hSlash := congrFun hEigen z
  change (f ∣[(2 : ℤ)] W) z = eigenvalue * f z at hSlash
  rw [ModularForm.slash_apply, hAction, σ, if_pos hDetPos, ContinuousAlgEquiv.refl_apply,
    hDet, abs_of_pos hNr, hDen] at hSlash
  norm_num only [Int.reduceSub, zpow_one, zpow_neg, zpow_natCast, Complex.ofReal_natCast] at hSlash
  change f zi * (N : ℂ) * (((N : ℂ) * (I * ((c : ℂ) * (t : ℂ)))) ^ (2 : ℕ))⁻¹ =
    eigenvalue * f z at hSlash
  have hDenSquare : ((N : ℂ) * (I * ((c : ℂ) * (t : ℂ)))) ^ 2 = -(N : ℂ) * (t : ℂ) ^ 2 := by
    linear_combination ((N : ℂ) ^ 2 * (c : ℂ) ^ 2 * (t : ℂ) ^ 2) * Complex.I_sq -
      ((N : ℂ) * (t : ℂ) ^ 2) * hSquare
  rw [hDenSquare, ← div_eq_mul_inv] at hSlash
  have hMul := (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr hN') (pow_ne_zero _ ht'))).mp hSlash
  change f zi = (-eigenvalue * (t : ℂ) ^ 2) * f z
  apply mul_right_cancel₀ hN'
  linear_combination hMul

/-- The corrected H1 follows from Dirichlet-series summability and the existence
of an elliptic cusp form that is a Fricke eigenform. -/
theorem correctedH1_of_fricke_eigenforms
    (hSum : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H1)
    (hModular : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (N : ℕ) (hN : 0 < N) (f : CuspForm (levelGroup N) 2) (eigenvalue : ℂ),
        eigenvalue ≠ 0 ∧ (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix N hN = eigenvalue • (f : ℍ → ℂ) ∧
        ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1 := by
  intro E hE
  obtain ⟨N, hN, f, eigenvalue, he, hEigen, hCoeff⟩ := hModular E
  obtain ⟨P, hP, hk, hSelf, hAgree, hReal, _, _⟩ :=
    real_selfDual_mellin_of_cuspForm E N hN f (-eigenvalue) (neg_ne_zero.mpr he)
      (hSum E) hCoeff (fun _ ht ↦ fricke_imaginary_axis N hN f eigenvalue hEigen ht)
  exact ⟨N, P, hN, hP, hk, hSelf, hAgree, hReal⟩

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.real_selfDual_mellin_of_cuspForm
#print axioms LeftToSolve.BSD.fricke_imaginary_axis
#print axioms LeftToSolve.BSD.correctedH1_of_fricke_eigenforms
