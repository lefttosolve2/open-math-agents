-- SPDX-License-Identifier: Apache-2.0
import SignChangeCertificates

/-!
# A simple central zero for the 43.a1 modular data

The odd functional equation makes the normalized Mellin kernel vanish at
the fixed point t = 1. The Fourier series divided by q is strictly
decreasing on 0 ≤ q ≤ 2/5. Hence the kernel is positive for t > 1 and
the first logarithmic moment is nonzero.

The public theorem uses the precise rational curve y² + y = x³ + x²
and the original weak BSD proposition. The supplied modularity, rank and
Fourier inputs are visible in its statement. It composes with the
convergence and Hasse coefficient lemmas used by SignChangeCertificates.

PARI/GP 2.19.1 verifies the conductor, rank bounds [1,1], root number -1,
Fricke eigenvalue +1 on the minus modular symbol, and the coefficient
prefix [1,-2,-2,2,-4,4]. Reproduce the arithmetic checks with

```gp
E = ellinit([0,1,1,0,0]);
ellglobalred(E)[1]
ellrank(E)
ellrootno(E)
[M,S] = msfromell(E,-1);
msatkinlehner(M,43)*S == S
ellan(E,6)
```

[43.a1](https://www.lmfdb.org/EllipticCurve/Q/43a1/)
[PARI modular symbols](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_symbols.html)
-/

open Complex Filter Finset MeasureTheory Set
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Topology

namespace LeftToSolve.BSD

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

private noncomputable def derivativeEnvelope (B : ℝ) (j : ℕ) : ℝ :=
  2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * B ^ j

/-- A ratio bound for the Hasse majorant gives a rigorous upper bound for the
entire derivative from the finite prefix. -/
theorem fourierSlope_le_prefix_add_geometric_tail {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) {q B r : ℝ} (hq : |q| ≤ B)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (m : ℕ)
    (hRatio : ∀ j ≥ m, B * ((j : ℝ) + 3) ≤ r * ((j : ℝ) + 1)) :
    (∑' j : ℕ, fourierSlopeTerm a q j) ≤
      (∑ j ∈ range m, fourierSlopeTerm a q j) +
        2 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * B ^ m / (1 - r) := by
  change _ ≤ _ + derivativeEnvelope B m / (1 - r)
  have hB : 0 ≤ B := (abs_nonneg q).trans hq
  have hStep (j : ℕ) (hj : m ≤ j) :
      derivativeEnvelope B (j + 1) ≤ r * derivativeEnvelope B j := by
    calc
      _ = (2 * ((j : ℝ) + 2) * B ^ j) * (B * ((j : ℝ) + 3)) := by
        simp only [derivativeEnvelope, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      _ ≤ (2 * ((j : ℝ) + 2) * B ^ j) * (r * ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hRatio j hj) (by positivity)
      _ = _ := by dsimp [derivativeEnvelope]; ring
  have hGeometric (n : ℕ) : derivativeEnvelope B (n + m) ≤ derivativeEnvelope B m * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = derivativeEnvelope B ((n + m) + 1) := by rw [Nat.succ_add]
        _ ≤ r * derivativeEnvelope B (n + m) := hStep _ (by omega)
        _ ≤ r * (derivativeEnvelope B m * r ^ n) := mul_le_mul_of_nonneg_left ih hr₀
        _ = _ := by rw [pow_succ]; ring
  have hNorm (j : ℕ) : ‖fourierSlopeTerm a q j‖ ≤ derivativeEnvelope B j := by
    simp only [fourierSlopeTerm, norm_mul, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
    have hj : |(a (j + 2) : ℝ)| ≤ 2 * ((j : ℝ) + 2) := by exact_mod_cast ha (j + 2)
    calc
      _ ≤ (((j : ℝ) + 1) * (2 * ((j : ℝ) + 2))) * B ^ j :=
        mul_le_mul (mul_le_mul_of_nonneg_left hj (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity) (by positivity)
      _ = _ := by dsimp [derivativeEnvelope]; ring
  have hGeom := (summable_geometric_of_lt_one hr₀ hr₁).mul_left (derivativeEnvelope B m)
  have hEnv (n : ℕ) := (hNorm (n + m)).trans (hGeometric n)
  have hTail := hGeom.of_norm_bounded hEnv
  have hSum := (summable_nat_add_iff m).mp hTail
  have hTailSum := hTail.tsum_le_tsum
    (fun n ↦ (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hEnv n)) hGeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, ← div_eq_mul_inv] at hTailSum
  rw [← hSum.sum_add_tsum_nat_add m]
  exact add_le_add_right hTailSum _

/-- The coefficients of 43.a1 through index six. -/
def a43Prefix (n : ℕ) : ℤ := [0, 1, -2, -2, 2, -4, 4][n]?.getD 0

/-- The full derivative is strictly negative, using only the first six
coefficients and the classical bound |a_n| ≤ 2n. -/
theorem fourierSlope43_le {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 7, a n = a43Prefix n) (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (2 / 5)) :
    (∑' j : ℕ, fourierSlopeTerm a q j) ≤ -(98 / 625 : ℝ) := by
  have hFinite : (∑ j ∈ range 5, fourierSlopeTerm a q j) ≤ -2 := by
    have h2 := hPrefix 2 (by decide)
    have h3 := hPrefix 3 (by decide)
    have h4 := hPrefix 4 (by decide)
    have h5 := hPrefix 5 (by decide)
    have h6 := hPrefix 6 (by decide)
    have hExact :
        (∑ j ∈ range 5, fourierSlopeTerm a q j) =
          -2 + q * (-4 + 6 * q) + q ^ 3 * (-16 + 20 * q) := by
      norm_num [sum_range_succ, fourierSlopeTerm, h2, h3, h4, h5, h6, a43Prefix]
      ring
    rw [hExact]
    have hA := mul_nonpos_of_nonneg_of_nonpos hq.1 (show -4 + 6 * q ≤ 0 by linarith [hq.2])
    have hB := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq.1 3)
      (show -16 + 20 * q ≤ 0 by linarith [hq.2])
    linarith
  have hRatio (j : ℕ) (hj : 5 ≤ j) :
      (2 / 5 : ℝ) * ((j : ℝ) + 3) ≤ (8 / 15 : ℝ) * ((j : ℝ) + 1) := by
    have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hq' : |q| ≤ 2 / 5 := by simpa only [abs_of_nonneg hq.1] using hq.2
  refine (fourierSlope_le_prefix_add_geometric_tail ha hq' (by norm_num) (by norm_num) 5 hRatio).trans ?_
  norm_num [derivativeEnvelope]
  linarith

theorem normalizedFourier43_strictAntiOn {a : ℕ → ℤ}
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 7, a n = a43Prefix n) :
    StrictAntiOn (normalizedFourier a) (Icc (0 : ℝ) (2 / 5)) := by
  have hDeriv (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (2 / 5)) :
      HasDerivAt (normalizedFourier a) (∑' j, fourierSlopeTerm a q j) q := by
    exact normalizedFourier_hasDerivAt ha
      ⟨lt_of_lt_of_le (by norm_num) hq.1, lt_of_le_of_lt hq.2 (by norm_num)⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun q hq ↦ (hDeriv q hq).continuousAt.continuousWithinAt) ?_
  intro q hq
  have hq' := interior_subset hq
  rw [(hDeriv q hq').deriv]
  exact (fourierSlope43_le ha hPrefix q hq').trans_lt (by norm_num)

private theorem q43_mem_Icc (t : ℝ) (ht : 1 ≤ t) : qConductor 43 t ∈ Icc (0 : ℝ) (2 / 5) := by
  let α := 2 * Real.pi / Real.sqrt 43
  have hSqrt : 0 < Real.sqrt (43 : ℝ) := by positivity
  have hSqrtLt : Real.sqrt (43 : ℝ) < 33 / 5 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hα : (19 / 20 : ℝ) < α := by
    apply (lt_div_iff₀ hSqrt).mpr
    linarith [Real.pi_gt_d2]
  have htα : (19 / 20 : ℝ) < α * t := hα.trans_le (le_mul_of_one_le_right (by linarith) ht)
  have hExp : (5 / 2 : ℝ) < Real.exp (19 / 20) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20) 4)
    norm_num [sum_range_succ]
  have hBig := hExp.trans (Real.exp_lt_exp.mpr htα)
  refine ⟨(Real.exp_pos _).le, ?_⟩
  dsimp [qConductor]
  rw [neg_mul, Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  change 1 ≤ (2 / 5 : ℝ) * Real.exp (α * t)
  linarith

/-- Boundary vanishing and monotone normalized Fourier data force the real
part of an odd self-dual kernel to be positive on the open tail. -/
theorem odd_tail_positive_of_decreasing_normalized_series {P : WeakFEPair ℂ}
    (hSelf : P.g = P.f) (hSign : P.ε = -1)
    {q F : ℝ → ℝ} {D : Set ℝ}
    (hQ : StrictAnti q) (hF : StrictAntiOn F D)
    (hQPos : ∀ t ≥ 1, 0 < q t) (hQMem : ∀ t ≥ 1, q t ∈ D)
    (hFourier : ∀ t ≥ 1, (P.f t).re = q t * F (q t)) :
    ∀ t > 1, 0 < (P.f t).re := by
  have hBoundary : P.f 1 = -P.f 1 := by
    simpa [one_div, hSelf, hSign, smul_eq_mul] using
      P.h_feq 1 (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp)
  have hZero : P.f 1 = 0 := by linear_combination (1 / 2 : ℂ) * hBoundary
  have hProduct : q 1 * F (q 1) = 0 := by
    rw [← hFourier 1 le_rfl, hZero, Complex.zero_re]
  have hAtOne : F (q 1) = 0 := (mul_eq_zero.mp hProduct).resolve_left (hQPos 1 le_rfl).ne'
  intro t ht
  have hlt := hF (hQMem t ht.le) (hQMem 1 le_rfl) (hQ ht)
  rw [hAtOne] at hlt
  rw [hFourier t ht.le]
  exact mul_pos (hQPos t ht.le) hlt

/-- A weight-two odd self-dual kernel with positive real tail has a simple
central zero. -/
theorem completed_order_eq_one_of_odd_positive_tail {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = -1)
    (hCont : ContinuousOn P.f (Ioi 1)) (hPos : ∀ t > 1, 0 < (P.f t).re) :
    analyticOrderAt P.Λ 1 = 1 := by
  have hUpper : analyticOrderAt P.Λ 1 ≤ 1 := by
    refine completed_order_le_of_sign_pattern hP hk hSelf hCont 1 0 (by decide)
      (by simpa using hSign) 1 Fin.elim0 (fun t ht ↦ ?_) ⟨2, by norm_num, ?_⟩
    · simpa using (hPos t ht).le
    · simpa using hPos 2 (by norm_num)
  have hEq : P.Λ 1 = -P.Λ 1 := by
    have h := P.functional_equation (1 : ℂ)
    rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
    simpa [hSign, smul_eq_mul, show (2 - 1 : ℂ) = 1 by norm_num] using h
  have hZero : P.Λ 1 = 0 := by linear_combination (1 / 2 : ℂ) * hEq
  refine le_antisymm hUpper ?_
  change ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt P.Λ 1
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hP.differentiable_Λ.analyticAt 1)]
  intro n hn
  obtain rfl := Nat.lt_one_iff.mp hn
  simpa only [iteratedDeriv_zero] using hZero


/-- The boundary zero and the six-coefficient derivative bound imply
positivity throughout the real tail for 43.a1. -/
theorem tail_positive_of_43_fourier_data {P : WeakFEPair ℂ}
    (hSelf : P.g = P.f) (hSign : P.ε = -1) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 7, a n = a43Prefix n)
    (hFourier : ∀ t ≥ 1, (P.f t).re = qConductor 43 t * normalizedFourier a (qConductor 43 t)) :
    ∀ t > 1, 0 < (P.f t).re := by
  have hSlope : -(2 * Real.pi / Real.sqrt (43 : ℝ)) < 0 := neg_neg_of_pos (by positivity)
  have hQ : StrictAnti (qConductor 43) := fun _ _ hxy ↦
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy hSlope)
  exact odd_tail_positive_of_decreasing_normalized_series hSelf hSign hQ
    (normalizedFourier43_strictAntiOn ha hPrefix) (fun t _ ↦ Real.exp_pos _)
    q43_mem_Icc hFourier

/-- A 43.a1 Fourier kernel has a simple central zero in its odd
functional-equation normalization. -/
theorem completed_order_eq_one_of_43_fourier_data {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = -1)
    (hCont : ContinuousOn P.f (Ioi 1)) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 7, a n = a43Prefix n)
    (hFourier : ∀ t ≥ 1, (P.f t).re = qConductor 43 t * normalizedFourier a (qConductor 43 t)) :
    analyticOrderAt P.Λ 1 = 1 :=
  completed_order_eq_one_of_odd_positive_tail hP hk hSelf hSign hCont
    (tail_positive_of_43_fourier_data hSelf hSign a ha hPrefix hFourier)

/-- The central derivative has positive real part for a real odd self-dual
kernel with positive real tail. -/
theorem completed_derivative_re_pos_of_odd_positive_tail {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = -1)
    (hCont : ContinuousOn P.f (Ioi 1)) (hReal : ∀ t > 1, (P.f t).im = 0)
    (hPos : ∀ t > 1, 0 < (P.f t).re) :
    0 < (deriv P.Λ 1).re := by
  have hOrder := completed_order_eq_one_of_odd_positive_tail hP hk hSelf hSign hCont hPos
  have hNonzero := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hP.differentiable_Λ.analyticAt 1)).mp hOrder).2
  let M : ℝ := ∫ t in Ioi (1 : ℝ), Real.log t ^ (1 : ℕ) * (P.f t).re
  have hCast : (∫ t in Ioi (1 : ℝ), Real.log t ^ (1 : ℕ) • P.f t) = (M : ℂ) := by
    dsimp [M]
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hf : ((P.f t).re : ℂ) = P.f t := by
      apply Complex.ext
      · simp
      · simp [hReal t ht]
    change Real.log t ^ (1 : ℕ) • P.f t = ((Real.log t ^ (1 : ℕ) * (P.f t).re : ℝ) : ℂ)
    rw [Complex.ofReal_mul, hf, Complex.real_smul]
  have hFold : iteratedDeriv 1 P.Λ 1 = (2 : ℂ) * M := by
    rw [central_derivative_eq_tail_logMoment hP hk hSelf, hSign, hCast]
    norm_num
  have hM₀ : 0 ≤ M :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (pow_nonneg (Real.log_pos ht).le _) (hPos t ht).le
  have hMNZ : M ≠ 0 := fun h ↦ hNonzero (by rw [hFold, h, Complex.ofReal_zero, mul_zero])
  rw [← iteratedDeriv_one, hFold, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (by norm_num) (lt_of_le_of_ne hM₀ hMNZ.symm)

/-- For the real 43.a1 Fourier kernel the completed central derivative
has positive real part. -/
theorem completed_derivative_re_pos_of_43_fourier_data {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = -1)
    (hCont : ContinuousOn P.f (Ioi 1)) (hReal : ∀ t > 1, (P.f t).im = 0) (a : ℕ → ℤ)
    (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 7, a n = a43Prefix n)
    (hFourier : ∀ t ≥ 1, (P.f t).re = qConductor 43 t * normalizedFourier a (qConductor 43 t)) :
    0 < (deriv P.Λ 1).re :=
  completed_derivative_re_pos_of_odd_positive_tail hP hk hSelf hSign hCont hReal
    (tail_positive_of_43_fourier_data hSelf hSign a ha hPrefix hFourier)

/-- The integral model with Cremona label 43a1. -/
def curve43 : WeierstrassCurve.Affine ℚ := ⟨0, 1, 1, 0, 0⟩

instance : curve43.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    norm_num [curve43, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩

/-- Rank one and the modular data of 43.a1 give exact weak BSD for this
rational curve. -/
theorem weakBSD_of_43_modular_certificate
    (f : CuspForm ((CongruenceSubgroup.Gamma0 43).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hRank : Module.finrank ℤ curve43.Point = 1)
    (hSum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n ↦ (curve43.LFunction n : ℂ)) s)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (curve43.LFunction n : ℂ))
    (hEigen : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix 43 (by decide) = (1 : ℂ) • (f : ℍ → ℂ))
    (hBound : ∀ n : ℕ, |(curve43.LFunction n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 7, curve43.LFunction n = a43Prefix n) :
    WeierstrassCurve.Affine.NumberField.WeakBSD curve43 := by
  have hFricke (t : ℝ) (ht : 0 < t) :
      f (ofComplex (I * ↑((Real.sqrt (43 : ℝ))⁻¹ * (1 / t)))) =
        ((-1 : ℂ) * (t : ℂ) ^ 2) * f (ofComplex (I * ↑((Real.sqrt (43 : ℝ))⁻¹ * t))) := by
    exact fricke_imaginary_axis 43 (by decide) f 1 hEigen ht
  obtain ⟨P, hP, hk, hSelf, hAgree, _, hSign, hKernel⟩ :=
    real_selfDual_mellin_of_cuspForm curve43 43 (by decide) f (-1) (by norm_num) hSum hCoeff hFricke
  have hFourier (t : ℝ) (ht : 1 ≤ t) :
      (P.f t).re = qConductor 43 t * normalizedFourier (fun n ↦ curve43.LFunction n) (qConductor 43 t) := by
    rw [hKernel]
    exact normalizedFourier_of_cuspForm_coefficients 43 f (fun n ↦ curve43.LFunction n)
      hCoeff t (zero_lt_one.trans_le ht)
  have hCont : ContinuousOn P.f (Ioi 1) := by
    rw [hKernel]
    let c : ℝ := (Real.sqrt (43 : ℝ))⁻¹
    have hc : 0 < c := by positivity
    have hg : ContinuousOn (fun t : ℝ ↦ f (ofComplex (I * (t : ℂ)))) (Ioi 0) := by fun_prop
    exact hg.comp (by fun_prop) (fun t ht ↦ mul_pos hc (zero_lt_one.trans ht))
  have hOrder := completed_order_eq_one_of_43_fourier_data hP hk hSelf hSign hCont
    (fun n ↦ curve43.LFunction n) hBound hPrefix hFourier
  let U (s : ℂ) := (Complex.exp (Complex.log (43 : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2))⁻¹
  have hU : AnalyticAt ℂ U 1 := (reciprocalCompletionFactor_differentiable 43).analyticAt 1
  have hU1 : U 1 ≠ 0 := inv_ne_zero (completionFactor_ne_zero_of_re_pos 43 (by norm_num))
  have hL : HasseWeil.HasAnalyticContinuation curve43 (U * P.Λ) :=
    analyticContinuation_of_completed_agreement curve43 43 hP hAgree
  refine ⟨U * P.Λ, hL.hasMeromorphicContinuation, ?_⟩
  rw [(hL.1 1).meromorphicOrderAt_eq, analyticOrderAt_mul hU (hP.differentiable_Λ.analyticAt 1),
    hU.analyticOrderAt_eq_zero.mpr hU1, zero_add, hOrder, hRank]
  norm_num

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.fourierSlope43_le
#print axioms LeftToSolve.BSD.completed_order_eq_one_of_odd_positive_tail
#print axioms LeftToSolve.BSD.completed_order_eq_one_of_43_fourier_data
#print axioms LeftToSolve.BSD.weakBSD_of_43_modular_certificate
#print axioms LeftToSolve.BSD.completed_derivative_re_pos_of_odd_positive_tail

#print axioms LeftToSolve.BSD.completed_derivative_re_pos_of_43_fourier_data
