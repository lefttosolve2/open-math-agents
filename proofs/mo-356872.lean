import OMAStatements.S_mo_356872
import Mathlib

namespace OMA.P356872

open MeasureTheory FourierTransform OMA.S_mo_356872
open scoped ContDiff SchwartzMap LineDeriv RealInnerProductSpace

/-- the unit vector e_j -/
noncomputable abbrev ee (j : Fin 2) : R2 := EuclideanSpace.single j (1 : ℝ)

/-- multiplication by 2 pi i x_j on Schwartz space -/
noncomputable def mulX (j : Fin 2) (G : 𝓢(R2, ℂ)) : 𝓢(R2, ℂ) :=
  (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun x : R2 => inner ℝ x (ee j)) G

lemma mulX_apply (j : Fin 2) (G : 𝓢(R2, ℂ)) (x : R2) :
    mulX j G x = (2 * Real.pi * Complex.I * (x j : ℂ)) * G x := by
  have h : (fun x : R2 => inner ℝ x (ee j)).HasTemperateGrowth := by fun_prop
  unfold mulX
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply h]
  simp [EuclideanSpace.inner_single_right]
  ring

lemma mulX_iter (j : Fin 2) (n : ℕ) (G : 𝓢(R2, ℂ)) (x : R2) :
    ((mulX j)^[n] G) x = (2 * Real.pi * Complex.I * (x j : ℂ)) ^ n * G x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mulX_apply, ih]
    ring

lemma partialDeriv_fourierInv (j : Fin 2) (G : 𝓢(R2, ℂ)) :
    partialDeriv j (⇑(𝓕⁻ G : 𝓢(R2, ℂ))) = ⇑(𝓕⁻ (mulX j G) : 𝓢(R2, ℂ)) := by
  funext ξ
  have h := SchwartzMap.lineDerivOp_fourierInv_eq G (ee j)
  have h2 := congrArg (fun S : 𝓢(R2, ℂ) => S ξ) h
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h2
  exact h2

lemma iterPartialDeriv_fourierInv (a b : ℕ) (G : 𝓢(R2, ℂ)) :
    iterPartialDeriv a b (⇑(𝓕⁻ G : 𝓢(R2, ℂ))) = ⇑(𝓕⁻ ((mulX 0)^[a] ((mulX 1)^[b] G)) : 𝓢(R2, ℂ)) := by
  have h : ∀ (j : Fin 2) (n : ℕ) (G : 𝓢(R2, ℂ)),
      (partialDeriv j)^[n] (⇑(𝓕⁻ G : 𝓢(R2, ℂ))) = ⇑(𝓕⁻ ((mulX j)^[n] G) : 𝓢(R2, ℂ)) := by
    intro j n
    induction n with
    | zero => intro G; rfl
    | succ n ih =>
      intro G
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, partialDeriv_fourierInv, ih]
  unfold iterPartialDeriv
  rw [h 1 b G, h 0 a]

/-- the exponential kernel -/
noncomputable def EE (ξ v : R2) : ℂ := Complex.exp ((↑(2 * Real.pi * ⟪v, ξ⟫) : ℂ) * Complex.I)

/-- the monomial weights -/
noncomputable def mon (α : ℕ × ℕ) (v : R2) : ℂ :=
  (2 * Real.pi * Complex.I * (v 0 : ℂ)) ^ α.1 * (2 * Real.pi * Complex.I * (v 1 : ℂ)) ^ α.2

lemma key_schwartz (X : R2 → R2) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hyp : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
          𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ)
    (G : 𝓢(R2, ℂ)) (ξ : R2) :
    ∫ v, EE ξ v • fderiv ℝ G v (X v)
      = ∑ α ∈ multiIndicesLe m, a α ξ * ∫ v, EE ξ v • (mon α v * G v) := by
  have h := hyp (𝓕⁻ G : 𝓢(R2, ℂ)) ξ
  rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq] at h
  rw [Real.fourierInv_eq'] at h
  unfold dirDeriv at h
  unfold EE
  rw [h]
  unfold diffOp
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [iterPartialDeriv_fourierInv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
  simp only [mulX_iter, mon]
  ring

/-- complexified component of X -/
noncomputable def Xc (X : R2 → R2) (j : Fin 2) (v : R2) : ℂ := ((X v j : ℝ) : ℂ)

/-- F ξ j = E ξ * Xc j -/
noncomputable def FF (X : R2 → R2) (ξ : R2) (j : Fin 2) (v : R2) : ℂ := EE ξ v * Xc X j v

lemma contDiff_EE (ξ : R2) : ContDiff ℝ ∞ (EE ξ) := by
  have h : ContDiff ℝ ∞ (fun v : R2 => 2 * Real.pi * ⟪v, ξ⟫) :=
    contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const)

lemma contDiff_Xc (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (j : Fin 2) : ContDiff ℝ ∞ (Xc X j) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 hX j)

lemma contDiff_FF (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (ξ : R2) (j : Fin 2) :
    ContDiff ℝ ∞ (FF X ξ j) :=
  (contDiff_EE ξ).mul (contDiff_Xc X hX j)

lemma continuous_mon (α : ℕ × ℕ) : Continuous (mon α) := by
  unfold mon
  fun_prop

lemma fderiv_decomp (G : R2 → ℂ) (v w : R2) :
    fderiv ℝ G v w = (w 0 : ℂ) * fderiv ℝ G v (ee 0) + (w 1 : ℂ) * fderiv ℝ G v (ee 1) := by
  have hw : w = (w 0) • ee 0 + (w 1) • ee 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hw]
  simp [map_add, map_smul]

lemma int_cc (f G : R2 → ℂ) (hf : Continuous f) (hG : Continuous G) (hGc : HasCompactSupport G) :
    Integrable (fun v => f v * G v) :=
  (hf.mul hG).integrable_of_hasCompactSupport hGc.mul_left

lemma ibp (F : R2 → ℂ) (hF : ContDiff ℝ ∞ F) (G : R2 → ℂ) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (w : R2) :
    ∫ v, F v * fderiv ℝ G v w = - ∫ v, fderiv ℝ F v w * G v := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact int_cc _ _ ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
      hG.continuous hGc
  · exact int_cc _ _ hF.continuous ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hGc.fderiv_apply (𝕜 := ℝ) w)
  · exact int_cc _ _ hF.continuous hG.continuous hGc
  · intro x _
    exact (hF.differentiable (by simp)).differentiableAt
  · intro x _
    exact (hG.differentiable (by simp)).differentiableAt

/-- the polynomial p ξ v -/
noncomputable def pp (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (ξ v : R2) : ℂ :=
  ∑ α ∈ multiIndicesLe m, a α ξ * mon α v

lemma continuous_pp (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (ξ : R2) : Continuous (pp m a ξ) := by
  unfold pp
  exact continuous_finsetSum _ (fun α _ => continuous_const.mul (continuous_mon α))

/-- the function that must vanish -/
noncomputable def HH (X : R2 → R2) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (ξ v : R2) : ℂ :=
  fderiv ℝ (FF X ξ 0) v (ee 0) + fderiv ℝ (FF X ξ 1) v (ee 1) + EE ξ v * pp m a ξ v

lemma continuous_dFF (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (ξ : R2) (j : Fin 2) (w : R2) :
    Continuous (fun v => fderiv ℝ (FF X ξ j) v w) :=
  ((contDiff_FF X hX ξ j).continuous_fderiv (by simp)).clm_apply continuous_const

lemma continuous_HH (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (ξ : R2) :
    Continuous (HH X m a ξ) := by
  unfold HH
  exact ((continuous_dFF X hX ξ 0 _).add (continuous_dFF X hX ξ 1 _)).add
    ((contDiff_EE ξ).continuous.mul (continuous_pp m a ξ))

lemma weak (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hyp : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
          𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ)
    (ξ : R2) (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ v, φ v • HH X m a ξ v = 0 := by
  have hGc : HasCompactSupport (fun v => (φ v : ℂ)) := hφc.comp_left Complex.ofReal_zero
  have hGs : ContDiff ℝ ∞ (fun v => (φ v : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  obtain ⟨G, hGv⟩ : ∃ G : 𝓢(R2, ℂ), ∀ v, G v = (φ v : ℂ) := ⟨hGc.toSchwartzMap hGs, fun v => rfl⟩
  have hGf : (⇑G : R2 → ℂ) = fun v => (φ v : ℂ) := funext hGv
  have hGc' : HasCompactSupport (⇑G : R2 → ℂ) := by rw [hGf]; exact hGc
  have hGs' : ContDiff ℝ ∞ (⇑G : R2 → ℂ) := by rw [hGf]; exact hGs
  have key := key_schwartz X m a hyp G ξ
  have h0 := ibp (FF X ξ 0) (contDiff_FF X hX ξ 0) G hGs' hGc' (ee 0)
  have h1 := ibp (FF X ξ 1) (contDiff_FF X hX ξ 1) G hGs' hGc' (ee 1)
  have hdG : ∀ w : R2, Continuous (fun v => fderiv ℝ (⇑G) v w) := fun w =>
    (hGs'.continuous_fderiv (by simp)).clm_apply continuous_const
  have hL : ∫ v, EE ξ v • fderiv ℝ G v (X v)
      = (∫ v, FF X ξ 0 v * fderiv ℝ G v (ee 0)) + ∫ v, FF X ξ 1 v * fderiv ℝ G v (ee 1) := by
    rw [← integral_add
      (int_cc _ _ (contDiff_FF X hX ξ 0).continuous (hdG _) (hGc'.fderiv_apply (𝕜 := ℝ) _))
      (int_cc _ _ (contDiff_FF X hX ξ 1).continuous (hdG _) (hGc'.fderiv_apply (𝕜 := ℝ) _))]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    simp only [smul_eq_mul, FF, Xc]
    rw [fderiv_decomp G v (X v)]
    ring
  have hR : ∑ α ∈ multiIndicesLe m, a α ξ * ∫ v, EE ξ v • (mon α v * G v)
      = ∫ v, (EE ξ v * pp m a ξ v) * G v := by
    have hint : ∀ α ∈ multiIndicesLe m,
        Integrable (fun v => a α ξ * (EE ξ v • (mon α v * G v))) := by
      intro α _
      have := (int_cc (fun v => EE ξ v * mon α v) G
        ((contDiff_EE ξ).continuous.mul (continuous_mon α)) G.continuous hGc').const_mul (a α ξ)
      refine this.congr (Filter.Eventually.of_forall (fun v => ?_))
      simp only [smul_eq_mul]
      ring
    calc ∑ α ∈ multiIndicesLe m, a α ξ * ∫ v, EE ξ v • (mon α v * G v)
        = ∑ α ∈ multiIndicesLe m, ∫ v, a α ξ * (EE ξ v • (mon α v * G v)) := by
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [integral_const_mul]
      _ = ∫ v, ∑ α ∈ multiIndicesLe m, a α ξ * (EE ξ v • (mon α v * G v)) :=
          (integral_finsetSum _ hint).symm
      _ = ∫ v, (EE ξ v * pp m a ξ v) * G v := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
          simp only [pp, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          ring
  have hsplit : ∫ v, φ v • HH X m a ξ v
      = (∫ v, fderiv ℝ (FF X ξ 0) v (ee 0) * G v) + (∫ v, fderiv ℝ (FF X ξ 1) v (ee 1) * G v)
        + ∫ v, (EE ξ v * pp m a ξ v) * G v := by
    have i0 := int_cc _ _ (continuous_dFF X hX ξ 0 (ee 0)) G.continuous hGc'
    have i1 := int_cc _ _ (continuous_dFF X hX ξ 1 (ee 1)) G.continuous hGc'
    have i2 : Integrable (fun v => (EE ξ v * pp m a ξ v) * G v) :=
      int_cc (fun v => EE ξ v * pp m a ξ v) G
        ((contDiff_EE ξ).continuous.mul (continuous_pp m a ξ)) G.continuous hGc'
    have i01 : Integrable (fun v => fderiv ℝ (FF X ξ 0) v (ee 0) * G v
        + fderiv ℝ (FF X ξ 1) v (ee 1) * G v) := i0.add i1
    rw [← integral_add i0 i1, ← integral_add i01 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    simp only [HH, hGv, Complex.real_smul]
    ring
  rw [hsplit, ← hR, ← key, hL, h0, h1]
  ring

lemma HH_zero (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hyp : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
          𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ)
    (ξ v : R2) : HH X m a ξ v = 0 := by
  have hcont := continuous_HH X hX m a ξ
  have hae : ∀ᵐ v, HH X m a ξ v = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable
      (fun φ hφ hφc => weak X hX m a hyp ξ φ hφ hφc)
  have h : HH X m a ξ = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae
  exact congrFun h v

lemma fderiv_EE (ξ v w : R2) :
    fderiv ℝ (EE ξ) v w = EE ξ v * (2 * Real.pi * Complex.I * ((⟪w, ξ⟫ : ℝ) : ℂ)) := by
  have hd : DifferentiableAt ℝ (EE ξ) v := ((contDiff_EE ξ).differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt (fun s : ℝ => EE ξ (v + s • w)) (fderiv ℝ (EE ξ) v w) 0 :=
    hd.hasFDerivAt.hasLineDerivAt w
  have h2 : HasDerivAt (fun s : ℝ => EE ξ (v + s • w))
      (EE ξ v * (2 * Real.pi * Complex.I * ((⟪w, ξ⟫ : ℝ) : ℂ))) 0 := by
    have hfun : (fun s : ℝ => EE ξ (v + s • w)) = fun s : ℝ =>
        Complex.exp (((2 * Real.pi * (⟪v, ξ⟫ + s * ⟪w, ξ⟫) : ℝ) : ℂ) * Complex.I) := by
      funext s
      simp [EE, inner_add_left, inner_smul_left]
    rw [hfun]
    have hb : HasDerivAt (fun s : ℝ => (2 * Real.pi * (⟪v, ξ⟫ + s * ⟪w, ξ⟫) : ℝ))
        (2 * Real.pi * ⟪w, ξ⟫) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (⟪w, ξ⟫)).const_add (⟪v, ξ⟫)).const_mul
        (2 * Real.pi)
      simpa using this
    have hc := (hb.ofReal_comp.mul_const Complex.I).cexp
    convert hc using 1
    simp [EE]
    ring
  exact h1.unique h2

lemma fderiv_FF (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (ξ : R2) (j : Fin 2) (v : R2) :
    fderiv ℝ (FF X ξ j) v (ee j)
      = EE ξ v * (fderiv ℝ (Xc X j) v (ee j) + 2 * Real.pi * Complex.I * (ξ j : ℂ) * Xc X j v) := by
  have hE : DifferentiableAt ℝ (EE ξ) v := ((contDiff_EE ξ).differentiable (by simp)).differentiableAt
  have hXc : DifferentiableAt ℝ (Xc X j) v :=
    ((contDiff_Xc X hX j).differentiable (by simp)).differentiableAt
  have hfun : FF X ξ j = fun v => EE ξ v * Xc X j v := rfl
  rw [hfun, fderiv_fun_mul hE hXc]
  simp [fderiv_EE, EuclideanSpace.inner_single_left]
  ring

lemma star (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hyp : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
          𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ)
    (ξ v : R2) :
    fderiv ℝ (Xc X 0) v (ee 0) + fderiv ℝ (Xc X 1) v (ee 1)
      + 2 * Real.pi * Complex.I * ((ξ 0 : ℂ) * Xc X 0 v + (ξ 1 : ℂ) * Xc X 1 v)
      + pp m a ξ v = 0 := by
  have h := HH_zero X hX m a hyp ξ v
  unfold HH at h
  rw [fderiv_FF X hX, fderiv_FF X hX] at h
  have hE : EE ξ v ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hE
  rw [mul_zero, ← h]
  ring

lemma Xc_poly (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hyp : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
          𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ)
    (j : Fin 2) :
    ∃ c : ℕ × ℕ → ℂ, ∀ v : R2,
      Xc X j v = ∑ α ∈ multiIndicesLe m, c α * (v 0 : ℂ) ^ α.1 * (v 1 : ℂ) ^ α.2 := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun α => (a α 0 - a α (ee j)) * (2 * Real.pi * Complex.I) ^ α.1
    * (2 * Real.pi * Complex.I) ^ α.2 / (2 * Real.pi * Complex.I), fun v => ?_⟩
  have h0 := star X hX m a hyp 0 v
  have h1 := star X hX m a hyp (ee j) v
  have h2 : 2 * Real.pi * Complex.I * Xc X j v = pp m a 0 v - pp m a (ee j) v := by
    fin_cases j
    · simp at h0 h1 ⊢
      linear_combination h1 - h0
    · simp at h0 h1 ⊢
      linear_combination h1 - h0
  have h3 : Xc X j v = (pp m a 0 v - pp m a (ee j) v) / (2 * Real.pi * Complex.I) := by
    rw [← h2]
    field_simp
  rw [h3]
  unfold pp
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  unfold mon
  rw [mul_pow, mul_pow]
  ring

/-- the point (t, 0) -/
noncomputable abbrev ln (t : ℝ) : R2 := EuclideanSpace.single (0 : Fin 2) t

lemma deriv0 (f : R2 → ℂ) (hf : Differentiable ℝ f) (m : ℕ) (c : ℕ × ℕ → ℂ)
    (hc : ∀ v : R2, f v = ∑ α ∈ multiIndicesLe m, c α * (v 0 : ℂ) ^ α.1 * (v 1 : ℂ) ^ α.2)
    (t : ℝ) :
    fderiv ℝ f (ln t) (ee 0)
      = ∑ α ∈ multiIndicesLe m, (c α * (α.1 : ℂ) * (0 : ℂ) ^ α.2) * (t : ℂ) ^ (α.1 - 1) := by
  have h1 : HasDerivAt (fun s : ℝ => f (ln t + s • ee 0)) (fderiv ℝ f (ln t) (ee 0)) 0 :=
    (hf (ln t)).hasFDerivAt.hasLineDerivAt (ee 0)
  have h2 : HasDerivAt (fun s : ℝ => f (ln t + s • ee 0))
      (∑ α ∈ multiIndicesLe m, (c α * (α.1 : ℂ) * (0 : ℂ) ^ α.2) * (t : ℂ) ^ (α.1 - 1)) 0 := by
    have hfun : (fun s : ℝ => f (ln t + s • ee 0)) = fun s : ℝ =>
        ∑ α ∈ multiIndicesLe m, c α * (((t + s : ℝ) : ℂ)) ^ α.1 * (0 : ℂ) ^ α.2 := by
      funext s
      rw [hc]
      simp
    rw [hfun]
    apply HasDerivAt.fun_sum
    intro α _
    have hb : HasDerivAt (fun s : ℝ => ((t + s : ℝ) : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).ofReal_comp
    have h := ((hb.pow α.1).const_mul (c α)).mul_const ((0 : ℂ) ^ α.2)
    exact h.congr_deriv (by rw [add_zero]; ring)
  exact h1.unique h2

lemma deriv1 (f : R2 → ℂ) (hf : Differentiable ℝ f) (m : ℕ) (c : ℕ × ℕ → ℂ)
    (hc : ∀ v : R2, f v = ∑ α ∈ multiIndicesLe m, c α * (v 0 : ℂ) ^ α.1 * (v 1 : ℂ) ^ α.2)
    (t : ℝ) :
    fderiv ℝ f (ln t) (ee 1)
      = ∑ α ∈ multiIndicesLe m, (c α * ((α.2 : ℂ) * (0 : ℂ) ^ (α.2 - 1))) * (t : ℂ) ^ α.1 := by
  have h1 : HasDerivAt (fun s : ℝ => f (ln t + s • ee 1)) (fderiv ℝ f (ln t) (ee 1)) 0 :=
    (hf (ln t)).hasFDerivAt.hasLineDerivAt (ee 1)
  have h2 : HasDerivAt (fun s : ℝ => f (ln t + s • ee 1))
      (∑ α ∈ multiIndicesLe m, (c α * ((α.2 : ℂ) * (0 : ℂ) ^ (α.2 - 1))) * (t : ℂ) ^ α.1) 0 := by
    have hfun : (fun s : ℝ => f (ln t + s • ee 1)) = fun s : ℝ =>
        ∑ α ∈ multiIndicesLe m, c α * (t : ℂ) ^ α.1 * ((s : ℝ) : ℂ) ^ α.2 := by
      funext s
      rw [hc]
      simp
    rw [hfun]
    apply HasDerivAt.fun_sum
    intro α _
    have hb : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h := (hb.pow α.2).const_mul (c α * (t : ℂ) ^ α.1)
    exact h.congr_deriv (by rw [Complex.ofReal_zero]; ring)
  exact h1.unique h2

lemma coeff_extract3 {ι : Type*} (S : Finset ι) (A1 A2 A3 : ι → ℂ) (e1 e2 e3 : ι → ℕ)
    (h : ∀ t : ℝ, ∑ i ∈ S, A1 i * (t : ℂ) ^ e1 i + ∑ i ∈ S, A2 i * (t : ℂ) ^ e2 i
      + ∑ i ∈ S, A3 i * (t : ℂ) ^ e3 i = 0) (k : ℕ) :
    ∑ i ∈ S, (if k = e1 i then A1 i else 0) + ∑ i ∈ S, (if k = e2 i then A2 i else 0)
      + ∑ i ∈ S, (if k = e3 i then A3 i else 0) = 0 := by
  set P : Polynomial ℂ := ∑ i ∈ S, Polynomial.C (A1 i) * Polynomial.X ^ e1 i
    + ∑ i ∈ S, Polynomial.C (A2 i) * Polynomial.X ^ e2 i
    + ∑ i ∈ S, Polynomial.C (A3 i) * Polynomial.X ^ e3 i with hP
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => (t : ℂ))
      Complex.ofReal_injective (fun t => ?_)
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP]
    simpa [Polynomial.eval_finsetSum] using h t
  have := congrArg (fun Q : Polynomial ℂ => Q.coeff k) hP0
  simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] using this

lemma top_coeff_zero (X : R2 → R2) (hX : ContDiff ℝ ∞ X) (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hyp : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
          𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ) :
    a (m, 0) 0 = 0 := by
  obtain ⟨c0, hc0⟩ := Xc_poly X hX m a hyp 0
  obtain ⟨c1, hc1⟩ := Xc_poly X hX m a hyp 1
  have hd : ∀ j, Differentiable ℝ (Xc X j) := fun j =>
    (contDiff_Xc X hX j).differentiable (by simp)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hid : ∀ t : ℝ,
      ∑ α ∈ multiIndicesLe m, (c0 α * (α.1 : ℂ) * (0 : ℂ) ^ α.2) * (t : ℂ) ^ (α.1 - 1)
      + ∑ α ∈ multiIndicesLe m, (c1 α * ((α.2 : ℂ) * (0 : ℂ) ^ (α.2 - 1))) * (t : ℂ) ^ α.1
      + ∑ α ∈ multiIndicesLe m,
          (a α 0 * (2 * Real.pi * Complex.I) ^ α.1 * (0 : ℂ) ^ α.2) * (t : ℂ) ^ α.1 = 0 := by
    intro t
    have h := star X hX m a hyp 0 (ln t)
    rw [deriv0 (Xc X 0) (hd 0) m c0 hc0 t, deriv1 (Xc X 1) (hd 1) m c1 hc1 t] at h
    have hp : pp m a 0 (ln t) = ∑ α ∈ multiIndicesLe m,
        (a α 0 * (2 * Real.pi * Complex.I) ^ α.1 * (0 : ℂ) ^ α.2) * (t : ℂ) ^ α.1 := by
      unfold pp
      refine Finset.sum_congr rfl (fun α _ => ?_)
      unfold mon
      have e0 : ((ln t) 0 : ℝ) = t := by simp
      have e1 : ((ln t) 1 : ℝ) = 0 := by simp
      rw [e0, e1, mul_pow, Complex.ofReal_zero, mul_zero]
      ring
    have hz : 2 * Real.pi * Complex.I
        * ((((0 : R2) 0 : ℝ) : ℂ) * Xc X 0 (ln t) + (((0 : R2) 1 : ℝ) : ℂ) * Xc X 1 (ln t)) = 0 := by
      simp
    rw [hp, hz, add_zero] at h
    exact h
  have hco := coeff_extract3 _ _ _ _ _ _ _ hid m
  have s1 : ∑ α ∈ multiIndicesLe m,
      (if m = α.1 - 1 then c0 α * (α.1 : ℂ) * (0 : ℂ) ^ α.2 else 0) = 0 := by
    refine Finset.sum_eq_zero (fun α hα => ?_)
    have hle : α.1 + α.2 ≤ m := (Finset.mem_filter.1 hα).2
    split_ifs with h
    · have h0 : α.1 = 0 := by omega
      simp [h0]
    · rfl
  have s2 : ∑ α ∈ multiIndicesLe m,
      (if m = α.1 then c1 α * ((α.2 : ℂ) * (0 : ℂ) ^ (α.2 - 1)) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun α hα => ?_)
    have hle : α.1 + α.2 ≤ m := (Finset.mem_filter.1 hα).2
    split_ifs with h
    · have h0 : α.2 = 0 := by omega
      simp [h0]
    · rfl
  have s3 : ∑ α ∈ multiIndicesLe m,
      (if m = α.1 then a α 0 * (2 * Real.pi * Complex.I) ^ α.1 * (0 : ℂ) ^ α.2 else 0)
      = a (m, 0) 0 * (2 * Real.pi * Complex.I) ^ m := by
    rw [Finset.sum_eq_single (m, 0)]
    · simp
    · intro α hα hne
      have hle : α.1 + α.2 ≤ m := (Finset.mem_filter.1 hα).2
      split_ifs with h
      · exfalso
        apply hne
        ext
        · exact h.symm
        · show α.2 = 0
          omega
      · rfl
    · intro h
      exfalso
      apply h
      simp [multiIndicesLe]
  rw [s1, s2, s3] at hco
  simpa [hpi] using hco

end OMA.P356872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356872.main) := by
  rintro ⟨X, hX, -, -, m, a, -, hell, hyp⟩
  have h0 := OMA.P356872.top_coeff_zero X hX m a hyp
  refine hell 0 (EuclideanSpace.single 0 1) ?_ ?_
  · intro h
    have h1 := congrArg (fun v : OMA.S_mo_356872.R2 => v 0) h
    simp at h1
  · unfold OMA.S_mo_356872.principalSymbol
    refine Finset.sum_eq_zero (fun α hα => ?_)
    have hm : α.1 + α.2 = m := (Finset.mem_filter.1 hα).2
    by_cases h2 : α.2 = 0
    · have hα' : α = (m, 0) := by
        ext
        · show α.1 = m
          omega
        · exact h2
      rw [hα', h0]
      simp
    · simp [h2]
