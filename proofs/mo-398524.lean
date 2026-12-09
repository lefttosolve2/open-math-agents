import OMAStatements.S_mo_398524

/-!
# Proof of MathOverflow 398524: Operations commuting with fractional translation

Resolves MathOverflow 398524 by diagonalizing `T_s` via the unitary Fourier basis on
`L^2(AddCircle (2 * pi))` into multiplication by `omega |-> exp(-i * s * omega)` on `(-pi, pi]`,
proving that every bounded operator on `L^2(AddCircle T)` commuting with `M_{fourier 1}` is a
bounded measurable multiplier, decomposing `(-pi, pi]` into `ceil |s|` fiber slices of period
`2 * pi / |s|` to obtain the exact fiberwise matrix-multiplier commutant and the sharp dichotomy
at `|s| = 1` (with an explicit odd measure-preserving frequency swap for `|s| > 1`), and proving
that any componentwise map on real `l^2(Z)` commuting with `T_s` for `s notin Z` is additive and
bounded near `0`, hence linear.
-/

/-! ### Proof Implementation -/

namespace MO398524Proof

open scoped Classical
open MeasureTheory AddCircle OMA.S_mo_398524

noncomputable section

private abbrev L2C (T : ℝ) [Fact (0 < T)] := Lp ℂ 2 (haarAddCircle (T := T))

private abbrev l2C := lp (fun _ : ℤ => ℂ) 2

private local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩

private lemma measurable_mkCircle (T : ℝ) [Fact (0 < T)] :
    Measurable (fun x : ℝ => (x : AddCircle T)) :=
  (AddCircle.measurePreserving_mk T 0).measurable

private lemma lp_coeFn_finset_sum {α : Type*} {T : ℝ} [Fact (0 < T)]
    (s : Finset α) (f : α → L2C T) :
    ((∑ i ∈ s, f i : L2C T) : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun θ => ∑ i ∈ s, (f i : AddCircle T → ℂ) θ := by
  refine Finset.induction_on s ?_ ?_
  · filter_upwards [Lp.coeFn_zero ℂ 2 (haarAddCircle (T := T))] with θ h
    rw [Finset.sum_empty, Finset.sum_empty]
    exact h
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with θ h1 h2
    simp only [Pi.add_apply, Finset.sum_insert ha] at h1 ⊢
    rw [h1, h2]

/-! #### Section 1: Sinc kernel and multiplication operators on `L²(AddCircle T)` -/

private lemma sincFilter_int (m : ℤ) :
    sincFilter (m : ℝ) = if m = 0 then 1 else 0 := by
  unfold sincFilter
  by_cases hm : m = 0
  · simp [hm]
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    simp only [hmR, ↓reduceIte, hm]
    rw [mul_comm Real.pi (m : ℝ), Real.sin_int_mul_pi, zero_div]

private lemma sincFilter_ne_zero_of_not_int (x : ℝ) (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    sincFilter x ≠ 0 := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  unfold sincFilter
  rw [if_neg hx0]
  have hpi : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx0
  refine div_ne_zero ?_ hpi
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨m, hm⟩
  have : x = (m : ℝ) := by
    have := congrArg (fun t => t / Real.pi) hm
    simpa [mul_div_cancel_left₀, Real.pi_ne_zero, mul_comm] using this.symm
  exact hx m this

private lemma integral_exp_neg_I_mul (a : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ ω in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (a : ℂ) * (ω : ℂ)) =
        (sincFilter a : ℂ) := by
  by_cases ha : a = 0
  · subst ha
    simp only [sincFilter, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  · have hc : (-Complex.I * (a : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ha)
    have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    simp only [Complex.ofReal_neg] at hint
    rw [hint]
    unfold sincFilter
    rw [if_neg ha]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast
    rw [Complex.sin]
    have hexp1 :
        Complex.exp (-Complex.I * (a : ℂ) * -(Real.pi : ℂ)) =
          Complex.exp ((Real.pi : ℂ) * (a : ℂ) * Complex.I) := by
      congr 1; ring
    have hexp2 :
        Complex.exp (-Complex.I * (a : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (-((Real.pi : ℂ) * (a : ℂ) * Complex.I)) := by
      congr 1; ring
    have hexp3 :
        Complex.exp (-((Real.pi : ℂ) * (a : ℂ)) * Complex.I) =
          Complex.exp (-((Real.pi : ℂ) * (a : ℂ) * Complex.I)) := by
      congr 1; ring
    rw [hexp1, hexp2, hexp3]
    field_simp [hpi, haC, hI]
    rw [Complex.I_sq]
    ring

private lemma memLp_mul_of_bdd {T : ℝ} [Fact (0 < T)] (m : AddCircle T → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : ∀ θ, ‖m θ‖ ≤ C) (f : L2C T) :
    MemLp (fun θ => m θ * (f : AddCircle T → ℂ) θ) 2 (haarAddCircle (T := T)) := by
  have hmLp : MemLp m ⊤ (haarAddCircle (T := T)) :=
    MemLp.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact (Lp.memLp f).mul hmLp

private lemma eLpNorm_mul_le {T : ℝ} [Fact (0 < T)] (m : AddCircle T → ℂ)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ θ, ‖m θ‖ ≤ C) (f : L2C T) :
    eLpNorm (fun θ => m θ * (f : AddCircle T → ℂ) θ) 2 (haarAddCircle (T := T)) ≤
      ENNReal.ofReal C * eLpNorm (f : AddCircle T → ℂ) 2 (haarAddCircle (T := T)) := by
  calc
    eLpNorm (fun θ => m θ * (f : AddCircle T → ℂ) θ) 2 (haarAddCircle (T := T))
        ≤ eLpNorm (C • (f : AddCircle T → ℂ)) 2 (haarAddCircle (T := T)) := by
          refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun θ => ?_)
          simp only [Pi.smul_apply]
          rw [norm_mul, norm_smul, Real.norm_of_nonneg hC0]
          exact mul_le_mul_of_nonneg_right (hC θ) (norm_nonneg _)
    _ = ENNReal.ofReal C * eLpNorm (f : AddCircle T → ℂ) 2 (haarAddCircle (T := T)) := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC0]

private lemma mulOp_map_add {T : ℝ} [Fact (0 < T)] (m : AddCircle T → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : ∀ θ, ‖m θ‖ ≤ C) (f g : L2C T) :
    (memLp_mul_of_bdd m hm C hC (f + g)).toLp (fun θ => m θ * (f + g : L2C T) θ) =
      (memLp_mul_of_bdd m hm C hC f).toLp (fun θ => m θ * f θ) +
        (memLp_mul_of_bdd m hm C hC g).toLp (fun θ => m θ * g θ) := by
  apply Lp.ext
  filter_upwards [(memLp_mul_of_bdd m hm C hC (f + g)).coeFn_toLp,
    Lp.coeFn_add ((memLp_mul_of_bdd m hm C hC f).toLp _)
      ((memLp_mul_of_bdd m hm C hC g).toLp _),
    (memLp_mul_of_bdd m hm C hC f).coeFn_toLp,
    (memLp_mul_of_bdd m hm C hC g).coeFn_toLp,
    Lp.coeFn_add f g] with θ h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h2 h5 ⊢
  rw [h1, h2, h3, h4, h5, mul_add]

private lemma mulOp_map_smul {T : ℝ} [Fact (0 < T)] (m : AddCircle T → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : ∀ θ, ‖m θ‖ ≤ C) (c : ℂ) (f : L2C T) :
    (memLp_mul_of_bdd m hm C hC (c • f)).toLp (fun θ => m θ * (c • f : L2C T) θ) =
      c • (memLp_mul_of_bdd m hm C hC f).toLp (fun θ => m θ * f θ) := by
  apply Lp.ext
  filter_upwards [(memLp_mul_of_bdd m hm C hC (c • f)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_mul_of_bdd m hm C hC f).toLp _),
    (memLp_mul_of_bdd m hm C hC f).coeFn_toLp,
    Lp.coeFn_smul c f] with θ h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

private lemma mulOp_bound {T : ℝ} [Fact (0 < T)] (m : AddCircle T → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : ∀ θ, ‖m θ‖ ≤ C) (f : L2C T) :
    ‖(memLp_mul_of_bdd m hm C hC f).toLp (fun θ => m θ * f θ)‖ ≤ max C 0 * ‖f‖ := by
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hCm : ∀ θ, ‖m θ‖ ≤ max C 0 := fun θ => (hC θ).trans (le_max_left C 0)
  rw [Lp.norm_toLp, Lp.norm_def]
  have hle := eLpNorm_mul_le m (max C 0) hC0 hCm f
  have hfin : eLpNorm (f : AddCircle T → ℂ) 2 (haarAddCircle (T := T)) ≠ ⊤ :=
    (Lp.memLp f).eLpNorm_ne_top
  have hmul_fin : ENNReal.ofReal (max C 0) *
      eLpNorm (f : AddCircle T → ℂ) 2 (haarAddCircle (T := T)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  calc
    (eLpNorm (fun θ => m θ * (f : AddCircle T → ℂ) θ) 2 (haarAddCircle (T := T))).toReal
        ≤ (ENNReal.ofReal (max C 0) *
            eLpNorm (f : AddCircle T → ℂ) 2 (haarAddCircle (T := T))).toReal :=
          ENNReal.toReal_mono hmul_fin hle
    _ = max C 0 * (eLpNorm (f : AddCircle T → ℂ) 2 (haarAddCircle (T := T))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

private def mulOp (T : ℝ) [Fact (0 < T)] (m : AddCircle T → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : ∀ θ, ‖m θ‖ ≤ C) : L2C T →L[ℂ] L2C T :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bdd m hm C hC f).toLp (fun θ => m θ * f θ)
      map_add' := mulOp_map_add m hm C hC
      map_smul' := mulOp_map_smul m hm C hC }
    (max C 0)
    (mulOp_bound m hm C hC)

private lemma mulOp_coeFn {T : ℝ} [Fact (0 < T)] (m : AddCircle T → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : ∀ θ, ‖m θ‖ ≤ C) (f : L2C T) :
    (mulOp T m hm C hC f : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun θ => m θ * (f : AddCircle T → ℂ) θ :=
  (memLp_mul_of_bdd m hm C hC f).coeFn_toLp

private lemma mulOp_comm {T : ℝ} [Fact (0 < T)]
    (m₁ m₂ : AddCircle T → ℂ) (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (C₁ C₂ : ℝ) (hC₁ : ∀ θ, ‖m₁ θ‖ ≤ C₁) (hC₂ : ∀ θ, ‖m₂ θ‖ ≤ C₂) :
    (mulOp T m₁ hm₁ C₁ hC₁).comp (mulOp T m₂ hm₂ C₂ hC₂) =
      (mulOp T m₂ hm₂ C₂ hC₂).comp (mulOp T m₁ hm₁ C₁ hC₁) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [mulOp_coeFn m₁ hm₁ C₁ hC₁ (mulOp T m₂ hm₂ C₂ hC₂ f),
    mulOp_coeFn m₂ hm₂ C₂ hC₂ f,
    mulOp_coeFn m₂ hm₂ C₂ hC₂ (mulOp T m₁ hm₁ C₁ hC₁ f),
    mulOp_coeFn m₁ hm₁ C₁ hC₁ f] with θ h1 h2 h3 h4
  simp only [ContinuousLinearMap.comp_apply] at h1 h3 ⊢
  rw [h1, h2, h3, h4]
  ring

private lemma measurable_liftIoc {T : ℝ} [Fact (0 < T)] {a : ℝ} {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (AddCircle.liftIoc T a f) := by
  have heq : AddCircle.liftIoc T a f =
      fun θ => f ((AddCircle.measurableEquivIoc T a θ : ↥(Set.Ioc a (a + T))) : ℝ) := by
    funext θ
    rfl
  rw [heq]
  exact hf.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc T a).measurable)

/-! #### Section 2: Construction and properties of fractional translation `T_s` -/

private def shiftSymbol (s : ℝ) : AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
    (fun ω => Complex.exp (-Complex.I * (s : ℂ) * (ω : ℂ)))

private lemma measurable_shiftSymbol (s : ℝ) : Measurable (shiftSymbol s) := by
  unfold shiftSymbol
  refine measurable_liftIoc ?_
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul Complex.continuous_ofReal.measurable)

private lemma norm_shiftSymbol (s : ℝ) (θ : AddCircle (2 * Real.pi)) :
    ‖shiftSymbol s θ‖ = 1 := by
  simp only [shiftSymbol, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
  have heq : (-Complex.I * (s : ℂ) * ((AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ : ℝ) : ℂ)) =
      ((-s * (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private def shiftMulOp (s : ℝ) : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi) :=
  mulOp (2 * Real.pi) (shiftSymbol s) (measurable_shiftSymbol s) 1
    (fun θ => (norm_shiftSymbol s θ).le)

private lemma shiftMulOp_coeFn (s : ℝ) (f : L2C (2 * Real.pi)) :
    (shiftMulOp s f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haarAddCircle (T := 2 * Real.pi)]
      fun θ => shiftSymbol s θ * (f : AddCircle (2 * Real.pi) → ℂ) θ :=
  mulOp_coeFn (shiftSymbol s) (measurable_shiftSymbol s) 1 (fun θ => (norm_shiftSymbol s θ).le) f

private def fourierCLM : L2C (2 * Real.pi) ≃L[ℂ] l2C :=
  (fourierBasis (T := 2 * Real.pi)).repr.toContinuousLinearEquiv

private def fracTransOp (s : ℝ) : l2C →L[ℂ] l2C :=
  fourierCLM.toContinuousLinearMap.comp
    ((shiftMulOp s).comp fourierCLM.symm.toContinuousLinearMap)

private lemma fourierBasis_coeFn {T : ℝ} [Fact (0 < T)] (n : ℤ) :
    ((fourierBasis (T := T) n : L2C T) : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun θ => fourier n θ := by
  rw [coe_fourierBasis]
  exact coeFn_fourierLp 2 n

private lemma fourierCoeff_shiftSymbol_mul_fourier (s : ℝ) (j i : ℤ) :
    fourierCoeff (fun θ : AddCircle (2 * Real.pi) => shiftSymbol s θ * fourier j θ) i =
      (sincFilter ((i : ℝ) + s - (j : ℝ)) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ i (-Real.pi)]
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [htop]
  have hcongr :
      (∫ ω in (-Real.pi)..Real.pi,
        fourier (-i) (ω : AddCircle (2 * Real.pi)) •
          (shiftSymbol s (ω : AddCircle (2 * Real.pi)) *
            fourier j (ω : AddCircle (2 * Real.pi)))) =
      ∫ ω in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (((i : ℝ) + s - (j : ℝ) : ℝ) : ℂ) * (ω : ℂ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun ω hω => ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hω
    have hω' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa [htop] using hω
    simp only [smul_eq_mul, shiftSymbol, AddCircle.liftIoc_coe_apply hω', fourier_coe_apply]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  rw [hcongr, Complex.real_smul]
  exact integral_exp_neg_I_mul ((i : ℝ) + s - (j : ℝ))

private lemma evalCoord_bound (i : ℤ) (v : l2C) : ‖v i‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]
  exact lp.norm_apply_le_norm (by norm_num) v i

private def evalCoordCLM (i : ℤ) : l2C →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (evalCoord_bound i)

private lemma fracTransOp_hasSum (s : ℝ) (v : l2C) (i : ℤ) :
    HasSum (fun j : ℤ => v j * (sincFilter ((i : ℝ) + s - (j : ℝ)) : ℂ)) (fracTransOp s v i) := by
  let f : L2C (2 * Real.pi) := fourierCLM.symm v
  have hsum : HasSum (fun j : ℤ => v j • (fourierBasis (T := 2 * Real.pi) j)) f := by
    simpa [f, fourierCLM] using (fourierBasis (T := 2 * Real.pi)).hasSum_repr f
  let L : L2C (2 * Real.pi) →L[ℂ] ℂ :=
    (evalCoordCLM i).comp (fourierCLM.toContinuousLinearMap.comp (shiftMulOp s))
  have hLsum : HasSum (fun j : ℤ => L (v j • fourierBasis (T := 2 * Real.pi) j)) (L f) :=
    hsum.mapL L
  have hterm : ∀ j : ℤ,
      L (v j • fourierBasis (T := 2 * Real.pi) j) =
        v j * (sincFilter ((i : ℝ) + s - (j : ℝ)) : ℂ) := by
    intro j
    rw [map_smul, smul_eq_mul]
    congr 1
    change fourierBasis.repr (shiftMulOp s (fourierBasis j)) i = _
    rw [fourierBasis_repr]
    have hae : (shiftMulOp s (fourierBasis j) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haarAddCircle]
        fun θ => shiftSymbol s θ * fourier j θ := by
      filter_upwards [shiftMulOp_coeFn s (fourierBasis j),
        fourierBasis_coeFn (T := 2 * Real.pi) j] with θ h1 h2
      rw [h1, h2]
    rw [fourierCoeff_congr_ae hae]
    exact fourierCoeff_shiftSymbol_mul_fourier s j i
  have hLf : L f = fracTransOp s v i := rfl
  simp only [hterm, hLf] at hLsum
  exact hLsum

private lemma fracTransOp_isFractionalTranslation (s : ℝ) :
    IsFractionalTranslation s (fracTransOp s) :=
  fun v i => (fracTransOp_hasSum s v i).tsum_eq.symm

private lemma isFractionalTranslation_unique {s : ℝ} {T₁ T₂ : l2C →L[ℂ] l2C}
    (h₁ : IsFractionalTranslation s T₁) (h₂ : IsFractionalTranslation s T₂) : T₁ = T₂ := by
  ext v i
  rw [h₁ v i, h₂ v i]

private lemma isFractionalTranslation_preservesRealSignals {s : ℝ} {T : l2C →L[ℂ] l2C}
    (hT : IsFractionalTranslation s T) : PreservesRealSignals T := by
  intro v hv i
  have hTeq : T = fracTransOp s :=
    isFractionalTranslation_unique hT (fracTransOp_isFractionalTranslation s)
  subst hTeq
  have him : HasSum (fun _ : ℤ => (0 : ℝ)) (fracTransOp s v i).im := by
    have h := (fracTransOp_hasSum s v i).mapL Complex.imCLM
    have hz : ∀ j : ℤ,
        Complex.imCLM (v j * (sincFilter ((i : ℝ) + s - (j : ℝ)) : ℂ)) = 0 := by
      intro j
      simp [Complex.imCLM_apply, Complex.mul_im, hv j]
    simpa [hz] using h
  exact him.unique hasSum_zero

private lemma isFractionalTranslation_int {s : ℝ} {T : l2C →L[ℂ] l2C}
    (hT : IsFractionalTranslation s T) (m : ℤ) (hs : s = (m : ℝ)) (v : l2C) (i : ℤ) :
    T v i = v (i + m) := by
  rw [hT v i, hs]
  have hterm : ∀ j : ℤ,
      v j * (sincFilter ((i : ℝ) + (m : ℝ) - (j : ℝ)) : ℂ) =
        if j = i + m then v (i + m) else 0 := by
    intro j
    have hcast : (i : ℝ) + (m : ℝ) - (j : ℝ) = ((i + m - j : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, sincFilter_int]
    by_cases hj : j = i + m
    · subst hj; simp
    · have hne : i + m - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
      simp [hj, hne]
  simp only [hterm]
  rw [tsum_ite_eq]

/-! #### Section 3: Commutant of `M_{fourier 1}` on `L²(AddCircle T)` -/

private lemma norm_fourier_le_one (T : ℝ) [Fact (0 < T)] (n : ℤ) (θ : AddCircle T) :
    ‖fourier n θ‖ ≤ 1 := by
  rw [fourier_apply]
  exact (Circle.norm_coe _).le

private def fourierMulOp (T : ℝ) [Fact (0 < T)] (n : ℤ) : L2C T →L[ℂ] L2C T :=
  mulOp T (fun θ => fourier n θ) (fourier n).continuous.measurable 1
    (norm_fourier_le_one T n)

private lemma fourierMulOp_coeFn (T : ℝ) [Fact (0 < T)] (n : ℤ) (f : L2C T) :
    (fourierMulOp T n f : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun θ => fourier n θ * (f : AddCircle T → ℂ) θ :=
  mulOp_coeFn (fun θ => fourier n θ) (fourier n).continuous.measurable 1
    (norm_fourier_le_one T n) f

private lemma fourierMulOp_add (T : ℝ) [Fact (0 < T)] (m n : ℤ) :
    (fourierMulOp T m).comp (fourierMulOp T n) = fourierMulOp T (m + n) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [fourierMulOp_coeFn T m (fourierMulOp T n f),
    fourierMulOp_coeFn T n f, fourierMulOp_coeFn T (m + n) f] with θ h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply]
  rw [h1, h2, h3, ← mul_assoc, ← fourier_add]

private lemma fourierMulOp_zero (T : ℝ) [Fact (0 < T)] :
    fourierMulOp T 0 = ContinuousLinearMap.id ℂ (L2C T) := by
  ext f : 1
  apply Lp.ext
  filter_upwards [fourierMulOp_coeFn T 0 f] with θ h
  simpa using h

private lemma fourierMulOp_apply_fourierBasis (T : ℝ) [Fact (0 < T)] (n : ℤ) :
    fourierMulOp T n (fourierBasis (T := T) 0) = fourierBasis (T := T) n := by
  apply Lp.ext
  filter_upwards [fourierMulOp_coeFn T n (fourierBasis (T := T) 0),
    fourierBasis_coeFn (T := T) 0, fourierBasis_coeFn (T := T) n] with θ h1 h2 h3
  rw [h1, h2, h3, fourier_zero, mul_one]

private lemma commute_fourierMulOp_all (T : ℝ) [Fact (0 < T)] {B : L2C T →L[ℂ] L2C T}
    (h1 : B.comp (fourierMulOp T 1) = (fourierMulOp T 1).comp B) (n : ℤ) :
    B.comp (fourierMulOp T n) = (fourierMulOp T n).comp B := by
  have hneg1 : B.comp (fourierMulOp T (-1)) = (fourierMulOp T (-1)).comp B := by
    have hL : (fourierMulOp T (-1)).comp ((fourierMulOp T 1).comp B) = B := by
      rw [← ContinuousLinearMap.comp_assoc, fourierMulOp_add, neg_add_cancel, fourierMulOp_zero,
        ContinuousLinearMap.id_comp]
    have hR : (B.comp (fourierMulOp T 1)).comp (fourierMulOp T (-1)) = B := by
      rw [ContinuousLinearMap.comp_assoc, fourierMulOp_add, add_neg_cancel, fourierMulOp_zero,
        ContinuousLinearMap.comp_id]
    calc
      B.comp (fourierMulOp T (-1))
          = ((fourierMulOp T (-1)).comp ((fourierMulOp T 1).comp B)).comp (fourierMulOp T (-1)) :=
              by rw [hL]
      _ = ((fourierMulOp T (-1)).comp (B.comp (fourierMulOp T 1))).comp (fourierMulOp T (-1)) :=
              by rw [← h1]
      _ = (fourierMulOp T (-1)).comp ((B.comp (fourierMulOp T 1)).comp (fourierMulOp T (-1))) :=
              by rw [ContinuousLinearMap.comp_assoc]
      _ = (fourierMulOp T (-1)).comp B := by rw [hR]
  refine Int.induction_on n ?_ ?_ ?_
  · rw [fourierMulOp_zero, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  · intro k ih
    rw [← fourierMulOp_add, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc, h1, ← ContinuousLinearMap.comp_assoc]
  · intro k ih
    have hsub : (-(k : ℤ)) - 1 = -(k : ℤ) + (-1) := rfl
    rw [hsub, ← fourierMulOp_add, ← ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc, hneg1, ← ContinuousLinearMap.comp_assoc]

private lemma commute_fourierMulOp_neg_one_iff (T : ℝ) [Fact (0 < T)] (B : L2C T →L[ℂ] L2C T) :
    B.comp (fourierMulOp T (-1)) = (fourierMulOp T (-1)).comp B ↔
      B.comp (fourierMulOp T 1) = (fourierMulOp T 1).comp B := by
  constructor
  · intro h
    have hL : (fourierMulOp T 1).comp ((fourierMulOp T (-1)).comp B) = B := by
      rw [← ContinuousLinearMap.comp_assoc, fourierMulOp_add, add_neg_cancel, fourierMulOp_zero,
        ContinuousLinearMap.id_comp]
    have hR : (B.comp (fourierMulOp T (-1))).comp (fourierMulOp T 1) = B := by
      rw [ContinuousLinearMap.comp_assoc, fourierMulOp_add, neg_add_cancel, fourierMulOp_zero,
        ContinuousLinearMap.comp_id]
    calc
      B.comp (fourierMulOp T 1)
          = ((fourierMulOp T 1).comp ((fourierMulOp T (-1)).comp B)).comp (fourierMulOp T 1) :=
              by rw [hL]
      _ = ((fourierMulOp T 1).comp (B.comp (fourierMulOp T (-1)))).comp (fourierMulOp T 1) :=
              by rw [← h]
      _ = (fourierMulOp T 1).comp ((B.comp (fourierMulOp T (-1))).comp (fourierMulOp T 1)) :=
              by rw [ContinuousLinearMap.comp_assoc]
      _ = (fourierMulOp T 1).comp B := by rw [hR]
  · intro h
    exact commute_fourierMulOp_all T h (-1)

private lemma ae_eq_mul_of_commute_fourierMulOp (T : ℝ) [Fact (0 < T)] {B : L2C T →L[ℂ] L2C T}
    (h1 : B.comp (fourierMulOp T 1) = (fourierMulOp T 1).comp B) (f : L2C T) :
    (B f : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      fun θ => (B (fourierBasis (T := T) 0) : AddCircle T → ℂ) θ * (f : AddCircle T → ℂ) θ := by
  let h0 : L2C T := B (fourierBasis (T := T) 0)
  have hBbasis : ∀ n : ℤ, B (fourierBasis (T := T) n) = fourierMulOp T n h0 := by
    intro n
    rw [← fourierMulOp_apply_fourierBasis T n]
    have := congrArg (fun L => L (fourierBasis (T := T) 0)) (commute_fourierMulOp_all T h1 n)
    simpa [ContinuousLinearMap.comp_apply, h0] using this
  let c : ℤ → ℂ := fun n => (fourierBasis (T := T)).repr f n
  let q : ℕ → L2C T := fun N =>
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n • fourierBasis (T := T) n
  have hq_tendsto : Filter.Tendsto q Filter.atTop (nhds f) := by
    have hsum : HasSum (fun n : ℤ => c n • fourierBasis (T := T) n) f :=
      (fourierBasis (T := T)).hasSum_repr f
    have hcof : Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup (fun z : ℤ => z.natAbs), fun N hN x hx => ?_⟩
      rw [Finset.mem_Icc]
      have hle : x.natAbs ≤ N := le_trans (Finset.le_sup hx) hN
      omega
    exact hsum.comp hcof
  have hBq_tendsto : Filter.Tendsto (fun N => B (q N)) Filter.atTop (nhds (B f)) :=
    B.continuous.tendsto f |>.comp hq_tendsto
  have hBq_ae : ∀ N : ℕ,
      (B (q N) : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
        fun θ => (h0 : AddCircle T → ℂ) θ * (q N : AddCircle T → ℂ) θ := by
    intro N
    have hlin : B (q N) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n • fourierMulOp T n h0 := by
      simp only [q, map_sum, map_smul, hBbasis]
    rw [hlin]
    have hsumL :
        ((∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n • fourierMulOp T n h0 : L2C T) :
          AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
        fun θ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c n * (fourier n θ * (h0 : AddCircle T → ℂ) θ) := by
      have hfin := lp_coeFn_finset_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun n => c n • fourierMulOp T n h0)
      have hall : ∀ᵐ θ ∂haarAddCircle (T := T), ∀ n : ℤ,
          ((c n • fourierMulOp T n h0 : L2C T) : AddCircle T → ℂ) θ =
            c n * (fourier n θ * (h0 : AddCircle T → ℂ) θ) := by
        rw [ae_all_iff]
        intro n
        filter_upwards [Lp.coeFn_smul (c n) (fourierMulOp T n h0),
          fourierMulOp_coeFn T n h0] with θ hs hm
        simp only [Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs, hm]
      filter_upwards [hfin, hall] with θ h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun n _ => h2 n
    have hsumR :
        (q N : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
        fun θ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * fourier n θ := by
      have hfin := lp_coeFn_finset_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun n => c n • fourierBasis (T := T) n)
      have hall : ∀ᵐ θ ∂haarAddCircle (T := T), ∀ n : ℤ,
          ((c n • fourierBasis (T := T) n : L2C T) : AddCircle T → ℂ) θ =
            c n * fourier n θ := by
        rw [ae_all_iff]
        intro n
        filter_upwards [Lp.coeFn_smul (c n) (fourierBasis n),
          fourierBasis_coeFn (T := T) n] with θ hs hb
        simp only [Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [hs, hb]
      filter_upwards [hfin, hall] with θ h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun n _ => h2 n
    filter_upwards [hsumL, hsumR] with θ hL hR
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  have htm_q : TendstoInMeasure (haarAddCircle (T := T))
      (fun N => (q N : AddCircle T → ℂ)) Filter.atTop (f : AddCircle T → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun N => Lp.aestronglyMeasurable (q N)) (Lp.aestronglyMeasurable f) ?_
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' q f).mp hq_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ := htm_q.exists_seq_tendsto_ae
  have htm_Bq : TendstoInMeasure (haarAddCircle (T := T))
      (fun k => (B (q (ns k)) : AddCircle T → ℂ)) Filter.atTop (B f : AddCircle T → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun k => Lp.aestronglyMeasurable (B (q (ns k)))) (Lp.aestronglyMeasurable (B f)) ?_
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => B (q (ns k))) (B f)).mp
      (hBq_tendsto.comp hns_mono.tendsto_atTop)
  obtain ⟨ms, hms_mono, hms_ae⟩ := htm_Bq.exists_seq_tendsto_ae
  have hall_ae : ∀ᵐ θ ∂haarAddCircle (T := T), ∀ N : ℕ,
      (B (q N) : AddCircle T → ℂ) θ = (h0 : AddCircle T → ℂ) θ * (q N : AddCircle T → ℂ) θ :=
    ae_all_iff.mpr hBq_ae
  filter_upwards [hns_ae, hms_ae, hall_ae] with θ hθq hθBq hθeq
  have h1 : Filter.Tendsto (fun k => (B (q (ns (ms k))) : AddCircle T → ℂ) θ)
      Filter.atTop (nhds ((B f : AddCircle T → ℂ) θ)) := hθBq
  have h2 : Filter.Tendsto (fun k => (h0 : AddCircle T → ℂ) θ * (q (ns (ms k)) : AddCircle T → ℂ) θ)
      Filter.atTop (nhds ((h0 : AddCircle T → ℂ) θ * (f : AddCircle T → ℂ) θ)) :=
    (hθq.comp hms_mono.tendsto_atTop).const_mul _
  have h1' : Filter.Tendsto
      (fun k => (h0 : AddCircle T → ℂ) θ * (q (ns (ms k)) : AddCircle T → ℂ) θ)
      Filter.atTop (nhds ((B f : AddCircle T → ℂ) θ)) := by
    simpa [hθeq] using h1
  exact tendsto_nhds_unique h1' h2

private lemma exists_bdd_mul_of_commute_fourierMulOp (T : ℝ) [Fact (0 < T)] {B : L2C T →L[ℂ] L2C T}
    (h1 : B.comp (fourierMulOp T 1) = (fourierMulOp T 1).comp B) :
    ∃ (h : AddCircle T → ℂ), Measurable h ∧ (∀ θ, ‖h θ‖ ≤ ‖B‖) ∧
      ∀ f : L2C T, (B f : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
        fun θ => h θ * (f : AddCircle T → ℂ) θ := by
  let h0 : L2C T := B (fourierBasis (T := T) 0)
  let h1m : AddCircle T → ℂ := (Lp.aestronglyMeasurable h0).mk (h0 : AddCircle T → ℂ)
  have hh1m_meas : Measurable h1m := (Lp.aestronglyMeasurable h0).stronglyMeasurable_mk.measurable
  have hh1m_ae : (h0 : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)] h1m :=
    (Lp.aestronglyMeasurable h0).ae_eq_mk
  have hbound : ∀ᵐ θ ∂haarAddCircle (T := T), ‖h1m θ‖ ≤ ‖B‖ := by
    by_contra hnot
    have hpos : 0 < haarAddCircle (T := T) {θ | ‖B‖ < ‖h1m θ‖} := by
      have : {θ | ¬ ‖h1m θ‖ ≤ ‖B‖} = {θ | ‖B‖ < ‖h1m θ‖} := by
        ext θ; simp [not_le]
      rw [← this]
      exact pos_iff_ne_zero.mpr (by simpa [ae_iff] using hnot)
    have hunion : {θ | ‖B‖ < ‖h1m θ‖} =
        ⋃ k : ℕ, {θ | ‖B‖ + 1 / ((k : ℝ) + 1) ≤ ‖h1m θ‖} := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [hunion] at hpos
    have hex : ∃ k : ℕ, 0 < haarAddCircle (T := T) {θ | ‖B‖ + 1 / ((k : ℝ) + 1) ≤ ‖h1m θ‖} := by
      by_contra hall
      push Not at hall
      have h0 : haarAddCircle (T := T) (⋃ k : ℕ, {θ | ‖B‖ + 1 / ((k : ℝ) + 1) ≤ ‖h1m θ‖}) = 0 :=
        measure_iUnion_null (fun k => le_antisymm (hall k) bot_le)
      exact hpos.ne' h0
    rcases hex with ⟨k, hkpos⟩
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E : Set (AddCircle T) := {θ | ‖B‖ + ε ≤ ‖h1m θ‖}
    have hEmeas : MeasurableSet E :=
      measurableSet_le measurable_const hh1m_meas.norm
    let fE_fn : AddCircle T → ℂ := E.indicator (fun _ => (1 : ℂ))
    have hfE_mem : MemLp fE_fn 2 (haarAddCircle (T := T)) :=
      MemLp.of_bound (measurable_const.indicator hEmeas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ => by
          by_cases hθ : θ ∈ E <;> simp [fE_fn, hθ])
    let fE : L2C T := hfE_mem.toLp fE_fn
    have hBfE_ae : (B fE : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
        fun θ => h1m θ * fE_fn θ := by
      filter_upwards [ae_eq_mul_of_commute_fourierMulOp T h1 fE, hh1m_ae,
        hfE_mem.coeFn_toLp] with θ hA hB hC
      rw [hA, hB, hC]
    have hle_op : ‖B fE‖ ≤ ‖B‖ * ‖fE‖ := B.le_opNorm fE
    have hge : (‖B‖ + ε) * ‖fE‖ ≤ ‖B fE‖ := by
      have hnorm_ge : eLpNorm ((‖B‖ + ε) • fE_fn) 2 (haarAddCircle (T := T)) ≤
          eLpNorm (B fE : AddCircle T → ℂ) 2 (haarAddCircle (T := T)) := by
        rw [eLpNorm_congr_ae hBfE_ae]
        refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun θ => ?_)
        simp only [Pi.smul_apply]
        by_cases hθ : θ ∈ E
        · simp only [fE_fn, Set.indicator_of_mem hθ, norm_smul, norm_one, mul_one,
            Real.norm_of_nonneg (add_nonneg (norm_nonneg B) hε.le)]
          exact hθ
        · simp [fE_fn, Set.indicator_of_notMem hθ]
      have hnn : 0 ≤ ‖B‖ + ε := add_nonneg (norm_nonneg B) hε.le
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hnn] at hnorm_ge
      have hfEnorm : ‖fE‖ = (eLpNorm fE_fn 2 (haarAddCircle (T := T))).toReal :=
        Lp.norm_toLp fE_fn hfE_mem
      rw [hfEnorm, Lp.norm_def (B fE)]
      have hfinB : eLpNorm (B fE : AddCircle T → ℂ) 2 (haarAddCircle (T := T)) ≠ ⊤ :=
        (Lp.memLp (B fE)).eLpNorm_ne_top
      calc
        (‖B‖ + ε) * (eLpNorm fE_fn 2 (haarAddCircle (T := T))).toReal
            = (ENNReal.ofReal (‖B‖ + ε) *
                eLpNorm fE_fn 2 (haarAddCircle (T := T))).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn]
        _ ≤ (eLpNorm (B fE : AddCircle T → ℂ) 2 (haarAddCircle (T := T))).toReal :=
              ENNReal.toReal_mono hfinB hnorm_ge
    have hfE_pos : 0 < ‖fE‖ := by
      rw [norm_pos_iff]
      intro hzero
      have h0ae : fE_fn =ᵐ[haarAddCircle (T := T)] 0 := by
        have hc : (fE : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)] fE_fn := hfE_mem.coeFn_toLp
        rw [hzero] at hc
        filter_upwards [hc.symm, Lp.coeFn_zero ℂ 2 (haarAddCircle (T := T))] with θ h1 h2
        rw [h1, h2]
      have hE0 : haarAddCircle (T := T) E = 0 := by
        refine measure_mono_null (fun θ hθ => ?_) h0ae
        change fE_fn θ ≠ 0
        simp [fE_fn, hθ]
      exact hkpos.ne' hE0
    linarith [mul_lt_mul_of_pos_right (lt_add_of_pos_right ‖B‖ hε) hfE_pos]
  let h : AddCircle T → ℂ := fun θ => if ‖h1m θ‖ ≤ ‖B‖ then h1m θ else 0
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_le hh1m_meas.norm measurable_const) hh1m_meas measurable_const
  have hh_bdd : ∀ θ, ‖h θ‖ ≤ ‖B‖ := by
    intro θ
    dsimp [h]
    split_ifs with hθ
    · exact hθ
    · simp [norm_nonneg]
  have hh_ae : (h0 : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)] h := by
    filter_upwards [hh1m_ae, hbound] with θ h1 h2
    rw [h1]
    simp [h, h2]
  refine ⟨h, hh_meas, hh_bdd, fun f => ?_⟩
  filter_upwards [ae_eq_mul_of_commute_fourierMulOp T h1 f, hh_ae] with θ hA hB
  rw [hA, hB]

/-! #### Section 4: Fiber decomposition for all `s ≠ 0` and sharp dichotomy at `|s| = 1` -/

private lemma fiberPeriod_pos {s : ℝ} (hs : s ≠ 0) : 0 < fiberPeriod s := by
  unfold fiberPeriod
  exact div_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hs)

private lemma ae_smul_ennreal_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ENNReal} (hc : c ≠ 0) (P : α → Prop) :
    (∀ᵐ x ∂(c • μ), P x) ↔ ∀ᵐ x ∂μ, P x := by
  simp [ae_iff, hc]

private lemma measurePreserving_mk_haar (T : ℝ) [Fact (0 < T)] (a : ℝ) :
    MeasurePreserving (fun x : ℝ => (x : AddCircle T))
      (volume.restrict (Set.Ioc a (a + T)))
      (ENNReal.ofReal T • haarAddCircle (T := T)) := by
  have h := AddCircle.measurePreserving_mk T a
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := T)] at h
  exact h

private lemma ae_iff_Ioc {T : ℝ} [Fact (0 < T)] (a : ℝ) (P : AddCircle T → Prop) :
    (∀ᵐ (θ : AddCircle T) ∂haarAddCircle (T := T), P θ) ↔
      ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc a (a + T))), P (x : AddCircle T) := by
  have hT : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr Fact.out).ne'
  have hmp := measurePreserving_mk_haar T a
  constructor
  · intro h
    have hsmul : ∀ᵐ (θ : AddCircle T) ∂(ENNReal.ofReal T • haarAddCircle (T := T)), P θ :=
      (ae_smul_ennreal_iff hT P).mpr h
    exact hmp.quasiMeasurePreserving.ae hsmul
  · intro h
    let I := Set.Ioc a (a + T)
    let N : Set ℝ := toMeasurable (volume.restrict I) {x : ℝ | ¬ P (x : AddCircle T)}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN_sub : {x : ℝ | ¬ P (x : AddCircle T)} ⊆ N := subset_toMeasurable _ _
    have hN_null : volume.restrict I N = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp h
    let M : Set (AddCircle T) :=
      (fun θ => ((AddCircle.measurableEquivIoc T a θ : ↥I) : ℝ)) ⁻¹' N
    have hM_meas : MeasurableSet M :=
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc T a).measurable) hN_meas
    have hval_coe : ∀ {x : ℝ}, x ∈ I →
        ((AddCircle.measurableEquivIoc T a (x : AddCircle T) : ↥I) : ℝ) = x := by
      intro x hx
      exact AddCircle.liftIoc_coe_apply (f := id) hx
    have hM_null : (ENNReal.ofReal T • haarAddCircle (T := T)) M = 0 := by
      rw [← hmp.map_eq, Measure.map_apply (measurable_mkCircle T) hM_meas,
        Measure.restrict_apply ((measurable_mkCircle T) hM_meas)]
      have hsub : ((fun x : ℝ => (x : AddCircle T)) ⁻¹' M) ∩ I ⊆ N ∩ I := by
        rintro x ⟨hxM, hxI⟩
        refine ⟨?_, hxI⟩
        change ((AddCircle.measurableEquivIoc T a (x : AddCircle T) : ↥I) : ℝ) ∈ N at hxM
        rwa [hval_coe hxI] at hxM
      have hNI : volume (N ∩ I) = 0 := by
        rwa [Measure.restrict_apply hN_meas] at hN_null
      exact measure_mono_null hsub hNI
    have hP_sub : {θ : AddCircle T | ¬ P θ} ⊆ M := by
      intro θ hθ
      change ((AddCircle.measurableEquivIoc T a θ : ↥I) : ℝ) ∈ N
      refine hN_sub ?_
      change ¬ P (((AddCircle.measurableEquivIoc T a θ : ↥I) : ℝ) : AddCircle T)
      have hcoe : (((AddCircle.measurableEquivIoc T a θ : ↥I) : ℝ) : AddCircle T) = θ := by
        apply (AddCircle.measurableEquivIoc T a).injective
        apply Subtype.ext
        exact hval_coe (AddCircle.measurableEquivIoc T a θ).2
      rwa [hcoe]
    exact (ae_smul_ennreal_iff hT P).mp (ae_iff.mpr (measure_mono_null hP_sub hM_null))

private lemma ae_eq_iff_Ioc {T : ℝ} [Fact (0 < T)] (a : ℝ) (f g : AddCircle T → ℂ) :
    f =ᵐ[haarAddCircle (T := T)] g ↔
      ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc a (a + T))),
        f (x : AddCircle T) = g (x : AddCircle T) :=
  ae_iff_Ioc a (fun θ => f θ = g θ)

private lemma eLpNorm_haar_eq_Ioc {T : ℝ} [Fact (0 < T)] (a : ℝ) (f : AddCircle T → ℂ)
    (hf : AEStronglyMeasurable f (haarAddCircle (T := T))) :
    eLpNorm f 2 (haarAddCircle (T := T)) =
      ENNReal.ofReal (Real.sqrt T)⁻¹ *
        eLpNorm (fun x : ℝ => f (x : AddCircle T)) 2 (volume.restrict (Set.Ioc a (a + T))) := by
  have hTpos : 0 < T := Fact.out
  have hTne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hTpos).ne'
  have hmp := measurePreserving_mk_haar T a
  have hac : (ENNReal.ofReal T • haarAddCircle (T := T)) ≪ haarAddCircle (T := T) :=
    fun s hs => by rw [Measure.smul_apply, smul_eq_mul, hs, mul_zero]
  have hhf : AEStronglyMeasurable f (ENNReal.ofReal T • haarAddCircle (T := T)) :=
    hf.mono_ac hac
  have hcomp : eLpNorm (f ∘ (fun x : ℝ => (x : AddCircle T))) 2
      (volume.restrict (Set.Ioc a (a + T))) =
      eLpNorm f 2 (ENNReal.ofReal T • haarAddCircle (T := T)) :=
    eLpNorm_comp_measurePreserving hhf hmp
  change eLpNorm f 2 (haarAddCircle (T := T)) =
    ENNReal.ofReal (Real.sqrt T)⁻¹ *
      eLpNorm (f ∘ (fun x : ℝ => (x : AddCircle T))) 2 (volume.restrict (Set.Ioc a (a + T)))
  rw [hcomp, eLpNorm_smul_measure_of_ne_zero hTne, smul_eq_mul]
  have hpow : (ENNReal.ofReal T) ^ (1 / (2 : ENNReal)).toReal = ENNReal.ofReal (Real.sqrt T) := by
    have hhalf : (1 / (2 : ENNReal)).toReal = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [hhalf, ENNReal.ofReal_rpow_of_pos hTpos, Real.sqrt_eq_rpow]
  rw [hpow, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg T)),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hTpos).ne', ENNReal.ofReal_one, one_mul]

private lemma fiberInterval_partition {s : ℝ} (hs : s ≠ 0) (ω : ℝ)
    (hω : ω ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∃! j : Fin (fiberCount s), ω ∈ fiberInterval s j := by
  have hd : 0 < fiberPeriod s := fiberPeriod_pos hs
  have hdisj : ∀ j₁ j₂ : Fin (fiberCount s),
      ω ∈ fiberInterval s j₁ → ω ∈ fiberInterval s j₂ → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂
    by_contra hne
    wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
    · exact this j₂ j₁ h₂ h₁ (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    have hstep : ((j₁ : ℝ) + 1) ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h1r : ω ≤ -Real.pi + ((j₁ : ℝ) + 1) * fiberPeriod s := (le_min_iff.mp h₁.2).2
    have h2l : -Real.pi + (j₂ : ℝ) * fiberPeriod s < ω := h₂.1
    nlinarith
  have hpos : 0 < (ω + Real.pi) / fiberPeriod s := div_pos (by linarith [hω.1]) hd
  let k : ℕ := Nat.ceil ((ω + Real.pi) / fiberPeriod s) - 1
  have hceil_pos : 1 ≤ Nat.ceil ((ω + Real.pi) / fiberPeriod s) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hk_lt_ceil : (k : ℝ) < (ω + Real.pi) / fiberPeriod s := by
    have hk1 : k + 1 = Nat.ceil ((ω + Real.pi) / fiberPeriod s) := Nat.sub_add_cancel hceil_pos
    have : ¬ (ω + Real.pi) / fiberPeriod s ≤ (k : ℝ) := by
      intro hle
      have := Nat.ceil_le.mpr hle
      omega
    exact lt_of_not_ge this
  have hle_k1 : (ω + Real.pi) / fiberPeriod s ≤ (k : ℝ) + 1 := by
    have hk1 : k + 1 = Nat.ceil ((ω + Real.pi) / fiberPeriod s) := Nat.sub_add_cancel hceil_pos
    have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [← this, hk1]
    exact Nat.le_ceil _
  have hk_lt_N : k < fiberCount s := by
    have h1 : (k : ℝ) < |s| := by
      calc
        (k : ℝ) < (ω + Real.pi) / fiberPeriod s := hk_lt_ceil
        _ ≤ (2 * Real.pi) / fiberPeriod s :=
          div_le_div_of_nonneg_right (by linarith [hω.2]) hd.le
        _ = |s| := by
          unfold fiberPeriod
          have habs : |s| ≠ 0 := abs_ne_zero.mpr hs
          field_simp [habs, Real.pi_ne_zero]
    exact Nat.lt_ceil.mpr h1
  have hk_mem : ω ∈ fiberInterval s ⟨k, hk_lt_N⟩ := by
    refine ⟨?_, le_min hω.2 ?_⟩
    · have := (lt_div_iff₀ hd).mp hk_lt_ceil; linarith
    · have := (div_le_iff₀ hd).mp hle_k1; linarith
  exact ⟨⟨k, hk_lt_N⟩, hk_mem, fun j hj => hdisj j ⟨k, hk_lt_N⟩ hj hk_mem⟩

private lemma fiber_pi_memLp {s : ℝ} (_hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (k : Fin (fiberCount s)) (f : L2C (2 * Real.pi)) :
    MemLp
      (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) fun t =>
        if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
          (f : AddCircle (2 * Real.pi) → ℂ)
            ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
        else 0)
      2 (haarAddCircle (T := fiberPeriod s)) ∧
    eLpNorm
      (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) fun t =>
        if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
          (f : AddCircle (2 * Real.pi) → ℂ)
            ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
        else 0)
      2 (haarAddCircle (T := fiberPeriod s)) ≤
      ENNReal.ofReal (Real.sqrt |s|) *
        eLpNorm (f : AddCircle (2 * Real.pi) → ℂ) 2 (haarAddCircle (T := 2 * Real.pi)) := by
  let d := fiberPeriod s
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let f_m : AddCircle (2 * Real.pi) → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf_m_meas : Measurable f_m := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf_m_ae : (f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haarAddCircle] f_m :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  let g_fn : ℝ → ℂ := fun t =>
    if t + (k : ℝ) * d ≤ Real.pi then
      (f : AddCircle (2 * Real.pi) → ℂ) ((t + (k : ℝ) * d : ℝ) : AddCircle (2 * Real.pi))
    else 0
  let gm_fn : ℝ → ℂ := fun t =>
    if t + (k : ℝ) * d ≤ Real.pi then
      f_m ((t + (k : ℝ) * d : ℝ) : AddCircle (2 * Real.pi))
    else 0
  have hgm_meas : Measurable (AddCircle.liftIoc d (-Real.pi) gm_fn) := by
    refine measurable_liftIoc ?_
    refine Measurable.ite (measurableSet_le (measurable_id.add measurable_const) measurable_const)
      ?_ measurable_const
    exact hf_m_meas.comp ((measurable_mkCircle (2 * Real.pi)).comp
      (measurable_id.add measurable_const))
  have h2pi_ae : ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      (f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) =
        f_m (ω : AddCircle (2 * Real.pi)) := by
    have := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp hf_m_ae
    rwa [htop] at this
  have hae_Ioc : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + d))),
      g_fn t = gm_fn t := by
    have hshift_ae : ∀ᵐ (t : ℝ) ∂volume,
        t + (k : ℝ) * d ∈ Set.Ioc (-Real.pi) Real.pi →
          (f : AddCircle (2 * Real.pi) → ℂ) ((t + (k : ℝ) * d : ℝ) : AddCircle (2 * Real.pi)) =
            f_m ((t + (k : ℝ) * d : ℝ) : AddCircle (2 * Real.pi)) := by
      have hmp := measurePreserving_add_right (volume : Measure ℝ) ((k : ℝ) * d)
      exact hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioc).mp h2pi_ae)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hshift_ae] with t ht htmem
    dsimp [g_fn, gm_fn]
    split_ifs with hle
    · refine ht ⟨?_, hle⟩
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd.out.le
      linarith [htmem.1]
    · rfl
  have hae_lift : AddCircle.liftIoc d (-Real.pi) g_fn =ᵐ[haarAddCircle (T := d)]
      AddCircle.liftIoc d (-Real.pi) gm_fn := by
    rw [ae_eq_iff_Ioc (T := d) (-Real.pi)]
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_Ioc ⊢
    filter_upwards [hae_Ioc] with t ht htmem
    rw [AddCircle.liftIoc_coe_apply htmem, AddCircle.liftIoc_coe_apply htmem, ht htmem]
  have hmeas_lift : AEStronglyMeasurable (AddCircle.liftIoc d (-Real.pi) g_fn)
      (haarAddCircle (T := d)) :=
    hgm_meas.aestronglyMeasurable.congr hae_lift.symm
  have hnorm_le :
      eLpNorm (AddCircle.liftIoc d (-Real.pi) g_fn) 2 (haarAddCircle (T := d)) ≤
        ENNReal.ofReal (Real.sqrt |s|) *
          eLpNorm (f : AddCircle (2 * Real.pi) → ℂ) 2 (haarAddCircle (T := 2 * Real.pi)) := by
    rw [eLpNorm_haar_eq_Ioc (T := d) (-Real.pi) _ hmeas_lift,
      eLpNorm_haar_eq_Ioc (T := 2 * Real.pi) (-Real.pi) _ (Lp.aestronglyMeasurable f), htop]
    have hlhs :
        eLpNorm (fun t : ℝ => AddCircle.liftIoc d (-Real.pi) g_fn (t : AddCircle d)) 2
          (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + d))) =
        eLpNorm g_fn 2 (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + d))) := by
      refine eLpNorm_congr_ae ?_
      change ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + d))), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht => AddCircle.liftIoc_coe_apply ht
    rw [hlhs, ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc,
      ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc]
    let fInd : ℝ → ℂ := (Set.Ioc (-Real.pi) Real.pi).indicator
      (fun ω : ℝ => (f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)))
    have hfInd_meas : AEStronglyMeasurable fInd volume := by
      refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr ?_
      refine (hf_m_meas.comp (measurable_mkCircle (2 * Real.pi))).aestronglyMeasurable.congr ?_
      exact h2pi_ae.mono (fun _ h => h.symm)
    have hmp_add := measurePreserving_add_right (volume : Measure ℝ) ((k : ℝ) * d)
    have hcomp_eq : eLpNorm (fInd ∘ (fun t : ℝ => t + (k : ℝ) * d)) 2 volume =
        eLpNorm fInd 2 volume :=
      eLpNorm_comp_measurePreserving hfInd_meas hmp_add
    have hshift_le : eLpNorm ((Set.Ioc (-Real.pi) (-Real.pi + d)).indicator g_fn) 2 volume ≤
        eLpNorm fInd 2 volume := by
      rw [← hcomp_eq]
      refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, fInd]
      by_cases ht1 : t ∈ Set.Ioc (-Real.pi) (-Real.pi + d)
      · simp only [Set.indicator_of_mem ht1, g_fn]
        split_ifs with ht2
        · have hmem : t + (k : ℝ) * d ∈ Set.Ioc (-Real.pi) Real.pi := by
            have hk0 : (0 : ℝ) ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd.out.le
            exact ⟨by linarith [ht1.1], ht2⟩
          simp [Set.indicator_of_mem hmem]
        · simp
      · simp [Set.indicator_of_notMem ht1]
    have hconst : ENNReal.ofReal (Real.sqrt d)⁻¹ =
        ENNReal.ofReal (Real.sqrt |s|) * ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      rw [show d = 2 * Real.pi / |s| from rfl, Real.sqrt_div h2pi.le, inv_div, div_eq_mul_inv]
    rw [hconst, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift_le bot_le) bot_le
  refine ⟨⟨hmeas_lift, lt_of_le_of_lt hnorm_le ?_⟩, hnorm_le⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top

private lemma fiberPi_map_add {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (k : Fin (fiberCount s)) (f g : L2C (2 * Real.pi)) :
    (fiber_pi_memLp hs hd k (f + g)).1.toLp _ =
      (fiber_pi_memLp hs hd k f).1.toLp _ + (fiber_pi_memLp hs hd k g).1.toLp _ := by
  apply Lp.ext
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h1 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fiber_pi_memLp hs hd k (f + g)).1.coeFn_toLp
  have h2 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (Lp.coeFn_add ((fiber_pi_memLp hs hd k f).1.toLp _)
      ((fiber_pi_memLp hs hd k g).1.toLp _))
  have h3 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fiber_pi_memLp hs hd k f).1.coeFn_toLp
  have h4 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fiber_pi_memLp hs hd k g).1.coeFn_toLp
  have hfg : ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      ((f + g : L2C (2 * Real.pi)) : AddCircle (2 * Real.pi) → ℂ)
        (ω : AddCircle (2 * Real.pi)) =
        (f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) +
          (g : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) := by
    have := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp (Lp.coeFn_add f g)
    rwa [htop] at this
  have hshift := (measurePreserving_add_right (volume : Measure ℝ)
    ((k : ℝ) * fiberPeriod s)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp hfg)
  rw [ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi), ae_restrict_iff' measurableSet_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4, hshift] with t ht1 ht2 ht3 ht4 hts htmem
  simp only [Pi.add_apply] at ht2 ⊢
  rw [ht1 htmem, ht2 htmem, ht3 htmem, ht4 htmem,
    AddCircle.liftIoc_coe_apply htmem, AddCircle.liftIoc_coe_apply htmem,
    AddCircle.liftIoc_coe_apply htmem]
  split_ifs with hle
  · refine hts ⟨?_, hle⟩
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * fiberPeriod s :=
      mul_nonneg (Nat.cast_nonneg _) hd.out.le
    linarith [htmem.1]
  · simp

private lemma fiberPi_map_smul {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (k : Fin (fiberCount s)) (c : ℂ) (f : L2C (2 * Real.pi)) :
    (fiber_pi_memLp hs hd k (c • f)).1.toLp _ =
      c • (fiber_pi_memLp hs hd k f).1.toLp _ := by
  apply Lp.ext
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h1 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fiber_pi_memLp hs hd k (c • f)).1.coeFn_toLp
  have h2 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (Lp.coeFn_smul c ((fiber_pi_memLp hs hd k f).1.toLp _))
  have h3 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fiber_pi_memLp hs hd k f).1.coeFn_toLp
  have hcf : ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      ((c • f : L2C (2 * Real.pi)) : AddCircle (2 * Real.pi) → ℂ)
        (ω : AddCircle (2 * Real.pi)) =
        c * (f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) := by
    have := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp (Lp.coeFn_smul c f)
    rwa [htop] at this
  have hshift := (measurePreserving_add_right (volume : Measure ℝ)
    ((k : ℝ) * fiberPeriod s)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp hcf)
  rw [ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi), ae_restrict_iff' measurableSet_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at h1 h2 h3
  filter_upwards [h1, h2, h3, hshift] with t ht1 ht2 ht3 hts htmem
  simp only [Pi.smul_apply, smul_eq_mul] at ht2 ⊢
  rw [ht1 htmem, ht2 htmem, ht3 htmem,
    AddCircle.liftIoc_coe_apply htmem, AddCircle.liftIoc_coe_apply htmem]
  split_ifs with hle
  · refine hts ⟨?_, hle⟩
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * fiberPeriod s :=
      mul_nonneg (Nat.cast_nonneg _) hd.out.le
    linarith [htmem.1]
  · simp

private lemma fiberPi_bound {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (k : Fin (fiberCount s)) (f : L2C (2 * Real.pi)) :
    ‖(fiber_pi_memLp hs hd k f).1.toLp _‖ ≤ Real.sqrt |s| * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hle := (fiber_pi_memLp hs hd k f).2
  have hfin : ENNReal.ofReal (Real.sqrt |s|) *
      eLpNorm (f : AddCircle (2 * Real.pi) → ℂ) 2 (haarAddCircle (T := 2 * Real.pi)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top
  calc
    (eLpNorm _ 2 (haarAddCircle (T := fiberPeriod s))).toReal
        ≤ (ENNReal.ofReal (Real.sqrt |s|) *
            eLpNorm (f : AddCircle (2 * Real.pi) → ℂ) 2
              (haarAddCircle (T := 2 * Real.pi))).toReal :=
          ENNReal.toReal_mono hfin hle
    _ = Real.sqrt |s| * (eLpNorm (f : AddCircle (2 * Real.pi) → ℂ) 2
          (haarAddCircle (T := 2 * Real.pi))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private def fiberPi {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (k : Fin (fiberCount s)) : L2C (2 * Real.pi) →L[ℂ] L2C (fiberPeriod s) :=
  LinearMap.mkContinuous
    { toFun := fun f => (fiber_pi_memLp hs hd k f).1.toLp _
      map_add' := fiberPi_map_add hs hd k
      map_smul' := fiberPi_map_smul hs hd k }
    (Real.sqrt |s|)
    (fiberPi_bound hs hd k)

private lemma fiberPi_coeFn {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (k : Fin (fiberCount s)) (f : L2C (2 * Real.pi)) :
    (fiberPi hs hd k f : AddCircle (fiberPeriod s) → ℂ) =ᵐ[haarAddCircle (T := fiberPeriod s)]
      AddCircle.liftIoc (fiberPeriod s) (-Real.pi) fun t =>
        if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
          (f : AddCircle (2 * Real.pi) → ℂ)
            ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
        else 0 :=
  (fiber_pi_memLp hs hd k f).1.coeFn_toLp

private lemma fiber_iota_memLp {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (j : Fin (fiberCount s)) (g : L2C (fiberPeriod s)) :
    MemLp
      (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun ω =>
        if ω ∈ fiberInterval s j then
          (g : AddCircle (fiberPeriod s) → ℂ)
            ((ω - (j : ℝ) * fiberPeriod s : ℝ) : AddCircle (fiberPeriod s))
        else 0)
      2 (haarAddCircle (T := 2 * Real.pi)) ∧
    eLpNorm
      (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun ω =>
        if ω ∈ fiberInterval s j then
          (g : AddCircle (fiberPeriod s) → ℂ)
            ((ω - (j : ℝ) * fiberPeriod s : ℝ) : AddCircle (fiberPeriod s))
        else 0)
      2 (haarAddCircle (T := 2 * Real.pi)) ≤
      ENNReal.ofReal (Real.sqrt |s|)⁻¹ *
        eLpNorm (g : AddCircle (fiberPeriod s) → ℂ) 2 (haarAddCircle (T := fiberPeriod s)) := by
  let d := fiberPeriod s
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let g_m : AddCircle d → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg_m_meas : Measurable g_m := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hg_m_ae : (g : AddCircle d → ℂ) =ᵐ[haarAddCircle (T := d)] g_m :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  let f_fn : ℝ → ℂ := fun ω =>
    if ω ∈ fiberInterval s j then
      (g : AddCircle d → ℂ) ((ω - (j : ℝ) * d : ℝ) : AddCircle d)
    else 0
  let fm_fn : ℝ → ℂ := fun ω =>
    if ω ∈ fiberInterval s j then
      g_m ((ω - (j : ℝ) * d : ℝ) : AddCircle d)
    else 0
  have hfm_meas : Measurable (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fm_fn) := by
    refine measurable_liftIoc ?_
    refine Measurable.ite measurableSet_Ioc ?_ measurable_const
    exact hg_m_meas.comp ((measurable_mkCircle d).comp (measurable_id.sub measurable_const))
  have hd_ae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + d))),
      (g : AddCircle d → ℂ) (t : AddCircle d) = g_m (t : AddCircle d) :=
    (ae_eq_iff_Ioc (T := d) (-Real.pi) _ _).mp hg_m_ae
  have hae_Ioc : ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), f_fn ω = fm_fn ω := by
    have hshift := (measurePreserving_add_right (volume : Measure ℝ)
      (-((j : ℝ) * d))).quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Ioc).mp hd_ae)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hshift] with ω hω _
    have hsub : ω + -((j : ℝ) * d) = ω - (j : ℝ) * d := by ring
    rw [hsub] at hω
    change (if ω ∈ fiberInterval s j then
        (g : AddCircle d → ℂ) ((ω - (j : ℝ) * d : ℝ) : AddCircle d) else 0) =
      if ω ∈ fiberInterval s j then g_m ((ω - (j : ℝ) * d : ℝ) : AddCircle d) else 0
    split_ifs with hmem
    · refine hω ⟨by linarith [hmem.1], ?_⟩
      have h2 := (le_min_iff.mp hmem.2).2
      linarith
    · rfl
  have hae_lift :
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f_fn =ᵐ[haarAddCircle (T := 2 * Real.pi)]
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fm_fn := by
    rw [ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop, ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_Ioc
    filter_upwards [hae_Ioc] with ω hω hωmem
    have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
    rw [AddCircle.liftIoc_coe_apply hωmem', AddCircle.liftIoc_coe_apply hωmem', hω hωmem]
  have hmeas_lift : AEStronglyMeasurable (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f_fn)
      (haarAddCircle (T := 2 * Real.pi)) :=
    hfm_meas.aestronglyMeasurable.congr hae_lift.symm
  have hnorm_le :
      eLpNorm (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f_fn) 2
          (haarAddCircle (T := 2 * Real.pi)) ≤
        ENNReal.ofReal (Real.sqrt |s|)⁻¹ *
          eLpNorm (g : AddCircle d → ℂ) 2 (haarAddCircle (T := d)) := by
    rw [eLpNorm_haar_eq_Ioc (T := 2 * Real.pi) (-Real.pi) _ hmeas_lift,
      eLpNorm_haar_eq_Ioc (T := d) (-Real.pi) _ (Lp.aestronglyMeasurable g), htop]
    have hlhs :
        eLpNorm (fun ω : ℝ => AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f_fn
            (ω : AddCircle (2 * Real.pi))) 2
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
        eLpNorm f_fn 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
      refine eLpNorm_congr_ae ?_
      change ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun ω hω => ?_
      exact AddCircle.liftIoc_coe_apply (by simpa [htop] using hω)
    rw [hlhs, ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc,
      ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc]
    let gInd : ℝ → ℂ := (Set.Ioc (-Real.pi) (-Real.pi + d)).indicator
      (fun t : ℝ => (g : AddCircle d → ℂ) (t : AddCircle d))
    have hgInd_meas : AEStronglyMeasurable gInd volume := by
      refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr ?_
      refine (hg_m_meas.comp (measurable_mkCircle d)).aestronglyMeasurable.congr ?_
      exact hd_ae.mono (fun _ h => h.symm)
    have hmp_sub := measurePreserving_add_right (volume : Measure ℝ) (-((j : ℝ) * d))
    have hcomp_eq : eLpNorm (gInd ∘ (fun ω : ℝ => ω + -((j : ℝ) * d))) 2 volume =
        eLpNorm gInd 2 volume :=
      eLpNorm_comp_measurePreserving hgInd_meas hmp_sub
    have hshift_le : eLpNorm ((Set.Ioc (-Real.pi) Real.pi).indicator f_fn) 2 volume ≤
        eLpNorm gInd 2 volume := by
      rw [← hcomp_eq]
      refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun ω => ?_)
      have heq : ω + -((j : ℝ) * d) = ω - (j : ℝ) * d := by ring
      change ‖(Set.Ioc (-Real.pi) Real.pi).indicator f_fn ω‖ ≤ ‖gInd (ω + -((j : ℝ) * d))‖
      rw [heq]
      by_cases hω : ω ∈ Set.Ioc (-Real.pi) Real.pi
      · rw [Set.indicator_of_mem hω]
        change ‖if ω ∈ fiberInterval s j then
            (g : AddCircle d → ℂ) ((ω - (j : ℝ) * d : ℝ) : AddCircle d) else 0‖ ≤ _
        split_ifs with hmem
        · have hsub : ω - (j : ℝ) * d ∈ Set.Ioc (-Real.pi) (-Real.pi + d) := by
            refine ⟨by linarith [hmem.1], ?_⟩
            have h2 := (le_min_iff.mp hmem.2).2
            linarith
          dsimp [gInd]
          rw [Set.indicator_of_mem hsub, QuotientAddGroup.mk_sub]
        · simp
      · rw [Set.indicator_of_notMem hω]; simp
    have hconst : ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ =
        ENNReal.ofReal (Real.sqrt |s|)⁻¹ * ENNReal.ofReal (Real.sqrt d)⁻¹ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      congr 1
      have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have habs : 0 < |s| := abs_pos.mpr hs
      rw [show d = 2 * Real.pi / |s| from rfl, Real.sqrt_div h2pi.le, inv_div]
      field_simp [(Real.sqrt_pos.mpr habs).ne', (Real.sqrt_pos.mpr h2pi).ne']
    rw [hconst, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hshift_le bot_le) bot_le
  refine ⟨⟨hmeas_lift, lt_of_le_of_lt hnorm_le ?_⟩, hnorm_le⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp g).eLpNorm_lt_top

private lemma fiberIota_map_add {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (j : Fin (fiberCount s)) (g₁ g₂ : L2C (fiberPeriod s)) :
    (fiber_iota_memLp hs hd j (g₁ + g₂)).1.toLp _ =
      (fiber_iota_memLp hs hd j g₁).1.toLp _ + (fiber_iota_memLp hs hd j g₂).1.toLp _ := by
  apply Lp.ext
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h1 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (fiber_iota_memLp hs hd j (g₁ + g₂)).1.coeFn_toLp
  have h2 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (Lp.coeFn_add ((fiber_iota_memLp hs hd j g₁).1.toLp _)
      ((fiber_iota_memLp hs hd j g₂).1.toLp _))
  have h3 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (fiber_iota_memLp hs hd j g₁).1.coeFn_toLp
  have h4 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (fiber_iota_memLp hs hd j g₂).1.coeFn_toLp
  rw [htop] at h1 h2 h3 h4
  have hg12 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp (Lp.coeFn_add g₁ g₂)
  have hshift := (measurePreserving_add_right (volume : Measure ℝ)
    (-((j : ℝ) * fiberPeriod s))).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp hg12)
  rw [ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop, ae_restrict_iff' measurableSet_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4, hshift] with ω hω1 hω2 hω3 hω4 hωs hωmem
  have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
  have hsub : ω + -((j : ℝ) * fiberPeriod s) = ω - (j : ℝ) * fiberPeriod s := by ring
  rw [hsub] at hωs
  simp only [Pi.add_apply] at hω2 ⊢
  rw [hω1 hωmem, hω2 hωmem, hω3 hωmem, hω4 hωmem,
    AddCircle.liftIoc_coe_apply hωmem', AddCircle.liftIoc_coe_apply hωmem',
    AddCircle.liftIoc_coe_apply hωmem']
  split_ifs with hmem
  · refine hωs ⟨by linarith [hmem.1], ?_⟩
    have := (le_min_iff.mp hmem.2).2
    linarith
  · simp

private lemma fiberIota_map_smul {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (j : Fin (fiberCount s)) (c : ℂ) (g : L2C (fiberPeriod s)) :
    (fiber_iota_memLp hs hd j (c • g)).1.toLp _ =
      c • (fiber_iota_memLp hs hd j g).1.toLp _ := by
  apply Lp.ext
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h1 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (fiber_iota_memLp hs hd j (c • g)).1.coeFn_toLp
  have h2 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (Lp.coeFn_smul c ((fiber_iota_memLp hs hd j g).1.toLp _))
  have h3 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (fiber_iota_memLp hs hd j g).1.coeFn_toLp
  rw [htop] at h1 h2 h3
  have hcg := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp (Lp.coeFn_smul c g)
  have hshift := (measurePreserving_add_right (volume : Measure ℝ)
    (-((j : ℝ) * fiberPeriod s))).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp hcg)
  rw [ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop, ae_restrict_iff' measurableSet_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at h1 h2 h3
  filter_upwards [h1, h2, h3, hshift] with ω hω1 hω2 hω3 hωs hωmem
  have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
  have hsub : ω + -((j : ℝ) * fiberPeriod s) = ω - (j : ℝ) * fiberPeriod s := by ring
  rw [hsub] at hωs
  simp only [Pi.smul_apply, smul_eq_mul] at hω2 ⊢
  rw [hω1 hωmem, hω2 hωmem, hω3 hωmem,
    AddCircle.liftIoc_coe_apply hωmem', AddCircle.liftIoc_coe_apply hωmem']
  split_ifs with hmem
  · refine hωs ⟨by linarith [hmem.1], ?_⟩
    have := (le_min_iff.mp hmem.2).2
    linarith
  · simp

private lemma fiberIota_bound {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (j : Fin (fiberCount s)) (g : L2C (fiberPeriod s)) :
    ‖(fiber_iota_memLp hs hd j g).1.toLp _‖ ≤ (Real.sqrt |s|)⁻¹ * ‖g‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hle := (fiber_iota_memLp hs hd j g).2
  have hfin : ENNReal.ofReal (Real.sqrt |s|)⁻¹ *
      eLpNorm (g : AddCircle (fiberPeriod s) → ℂ) 2
        (haarAddCircle (T := fiberPeriod s)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top
  calc
    (eLpNorm _ 2 (haarAddCircle (T := 2 * Real.pi))).toReal
        ≤ (ENNReal.ofReal (Real.sqrt |s|)⁻¹ *
            eLpNorm (g : AddCircle (fiberPeriod s) → ℂ) 2
              (haarAddCircle (T := fiberPeriod s))).toReal :=
          ENNReal.toReal_mono hfin hle
    _ = (Real.sqrt |s|)⁻¹ * (eLpNorm (g : AddCircle (fiberPeriod s) → ℂ) 2
          (haarAddCircle (T := fiberPeriod s))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]

private def fiberIota {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (j : Fin (fiberCount s)) : L2C (fiberPeriod s) →L[ℂ] L2C (2 * Real.pi) :=
  LinearMap.mkContinuous
    { toFun := fun g => (fiber_iota_memLp hs hd j g).1.toLp _
      map_add' := fiberIota_map_add hs hd j
      map_smul' := fiberIota_map_smul hs hd j }
    ((Real.sqrt |s|)⁻¹)
    (fiberIota_bound hs hd j)

private lemma fiberIota_coeFn {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (j : Fin (fiberCount s)) (g : L2C (fiberPeriod s)) :
    (fiberIota hs hd j g : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haarAddCircle (T := 2 * Real.pi)]
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun ω =>
        if ω ∈ fiberInterval s j then
          (g : AddCircle (fiberPeriod s) → ℂ)
            ((ω - (j : ℝ) * fiberPeriod s : ℝ) : AddCircle (fiberPeriod s))
        else 0 :=
  (fiber_iota_memLp hs hd j g).1.coeFn_toLp

private lemma fiber_sum_iota_pi {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (f : L2C (2 * Real.pi)) :
    (∑ k : Fin (fiberCount s), fiberIota hs hd k (fiberPi hs hd k f)) = f := by
  apply Lp.ext
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hsum := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (lp_coeFn_finset_sum Finset.univ (fun k : Fin (fiberCount s) =>
      fiberIota hs hd k (fiberPi hs hd k f)))
  rw [htop] at hsum
  have hall : ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      ∀ k : Fin (fiberCount s),
        (fiberIota hs hd k (fiberPi hs hd k f) : AddCircle (2 * Real.pi) → ℂ)
          (ω : AddCircle (2 * Real.pi)) =
          if ω ∈ fiberInterval s k then
            (f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) else 0 := by
    rw [ae_all_iff]
    intro k
    have hi := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
      (fiberIota_coeFn hs hd k (fiberPi hs hd k f))
    have hp := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
      (fiberPi_coeFn hs hd k f)
    rw [htop] at hi
    have hshift := (measurePreserving_add_right (volume : Measure ℝ)
      (-((k : ℝ) * fiberPeriod s))).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioc).mp hp)
    rw [ae_restrict_iff' measurableSet_Ioc] at hi ⊢
    filter_upwards [hi, hshift] with ω hωi hωs hωmem
    have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
    have hsub : ω + -((k : ℝ) * fiberPeriod s) = ω - (k : ℝ) * fiberPeriod s := by ring
    rw [hsub] at hωs
    rw [hωi hωmem, AddCircle.liftIoc_coe_apply hωmem']
    split_ifs with hmem
    · have htmem : ω - (k : ℝ) * fiberPeriod s ∈ Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s) := by
        refine ⟨by linarith [hmem.1], ?_⟩
        have := (le_min_iff.mp hmem.2).2
        linarith
      rw [hωs htmem, AddCircle.liftIoc_coe_apply htmem]
      have hcancel : ω - (k : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s = ω := by ring
      rw [hcancel, if_pos hωmem.2]
    · rfl
  rw [ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop, ae_restrict_iff' measurableSet_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at hsum hall
  filter_upwards [hsum, hall] with ω hωsum hωall hωmem
  rw [hωsum hωmem]
  obtain ⟨k0, hk0, huniq⟩ := fiberInterval_partition hs ω hωmem
  calc
    (∑ k : Fin (fiberCount s),
        (fiberIota hs hd k (fiberPi hs hd k f) : AddCircle (2 * Real.pi) → ℂ)
          (ω : AddCircle (2 * Real.pi)))
        = ∑ k : Fin (fiberCount s),
            if ω ∈ fiberInterval s k then
              (f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi))
            else 0 := Finset.sum_congr rfl fun k _ => hωall hωmem k
    _ = (f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) := by
          rw [Finset.sum_eq_single k0]
          · exact if_pos hk0
          · intro k _ hkne
            exact if_neg (fun hk => hkne (huniq k hk))
          · intro h; exact absurd (Finset.mem_univ k0) h

private def fiberSgn (s : ℝ) : ℤ := if 0 < s then -1 else 1

private lemma fourier_fiberSgn_eq_exp {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    fourier (fiberSgn s) (t : AddCircle (fiberPeriod s)) =
      Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  unfold fiberSgn fiberPeriod
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  by_cases hpos : 0 < s
  · rw [if_pos hpos, abs_of_pos hpos]
    push_cast; field_simp [hpi, hsC]
  · have hneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs
    rw [if_neg hpos, abs_of_neg hneg]
    push_cast; field_simp [hpi, hsC]

private lemma exp_shift_fiberPeriod {s : ℝ} (hs : s ≠ 0) (k : ℤ) (t : ℝ) :
    Complex.exp (-Complex.I * (s : ℂ) * ((t + (k : ℝ) * fiberPeriod s : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) := by
  have heq :
      -Complex.I * (s : ℂ) * ((t + (k : ℝ) * fiberPeriod s : ℝ) : ℂ) =
        -Complex.I * (s : ℂ) * (t : ℂ) +
          ((fiberSgn s * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold fiberSgn fiberPeriod
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    by_cases hpos : 0 < s
    · rw [if_pos hpos, abs_of_pos hpos]
      push_cast; field_simp [hsC]; ring
    · have hneg : s < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs
      rw [if_neg hpos, abs_of_neg hneg]
      push_cast; field_simp [hsC]; ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fiberPi_comp_shiftMulOp {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (k : Fin (fiberCount s)) :
    (fiberPi hs hd k).comp (shiftMulOp s) =
      (fourierMulOp (fiberPeriod s) (fiberSgn s)).comp (fiberPi hs hd k) := by
  ext f : 1
  apply Lp.ext
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hL := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fiberPi_coeFn hs hd k (shiftMulOp s f))
  have hR1 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fourierMulOp_coeFn (fiberPeriod s) (fiberSgn s) (fiberPi hs hd k f))
  have hR2 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fiberPi_coeFn hs hd k f)
  have hS := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp (shiftMulOp_coeFn s f)
  rw [htop] at hS
  have hSshift := (measurePreserving_add_right (volume : Measure ℝ)
    ((k : ℝ) * fiberPeriod s)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp hS)
  rw [ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi), ae_restrict_iff' measurableSet_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at hL hR1 hR2
  filter_upwards [hL, hR1, hR2, hSshift] with t htL htR1 htR2 htS htmem
  simp only [ContinuousLinearMap.comp_apply]
  rw [htL htmem, htR1 htmem, htR2 htmem, AddCircle.liftIoc_coe_apply htmem,
    AddCircle.liftIoc_coe_apply htmem]
  split_ifs with hle
  · have hmem : t + (k : ℝ) * fiberPeriod s ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * fiberPeriod s := mul_nonneg (Nat.cast_nonneg _) hd.out.le
      exact ⟨by linarith [htmem.1], hle⟩
    have hmem' : t + (k : ℝ) * fiberPeriod s ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      simpa [htop] using hmem
    rw [htS hmem, shiftSymbol, AddCircle.liftIoc_coe_apply hmem', fourier_fiberSgn_eq_exp hs]
    have hexp :
        Complex.exp (-Complex.I * (s : ℂ) * ((t + (k : ℝ) * fiberPeriod s : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) := by
      have h1 := exp_shift_fiberPeriod hs (k : ℕ) t
      have h2 : t + (((k : ℕ) : ℤ) : ℝ) * fiberPeriod s = t + (k : ℝ) * fiberPeriod s := by
        push_cast; rfl
      rwa [h2] at h1
    rw [hexp]
  · simp

private lemma shiftMulOp_comp_fiberIota {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (j : Fin (fiberCount s)) :
    (shiftMulOp s).comp (fiberIota hs hd j) =
      (fiberIota hs hd j).comp (fourierMulOp (fiberPeriod s) (fiberSgn s)) := by
  ext g : 1
  apply Lp.ext
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hL1 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (shiftMulOp_coeFn s (fiberIota hs hd j g))
  have hL2 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (fiberIota_coeFn hs hd j g)
  have hR := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (fiberIota_coeFn hs hd j (fourierMulOp (fiberPeriod s) (fiberSgn s) g))
  have hF := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (fourierMulOp_coeFn (fiberPeriod s) (fiberSgn s) g)
  rw [htop] at hL1 hL2 hR
  have hFshift := (measurePreserving_add_right (volume : Measure ℝ)
    (-((j : ℝ) * fiberPeriod s))).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp hF)
  rw [ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop, ae_restrict_iff' measurableSet_Ioc]
  rw [ae_restrict_iff' measurableSet_Ioc] at hL1 hL2 hR
  filter_upwards [hL1, hL2, hR, hFshift] with ω hωL1 hωL2 hωR hωF hωmem
  have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
  have hsub : ω + -((j : ℝ) * fiberPeriod s) = ω - (j : ℝ) * fiberPeriod s := by ring
  rw [hsub] at hωF
  simp only [ContinuousLinearMap.comp_apply]
  rw [hωL1 hωmem, hωL2 hωmem, hωR hωmem, AddCircle.liftIoc_coe_apply hωmem',
    AddCircle.liftIoc_coe_apply hωmem']
  split_ifs with hmem
  · have htmem : ω - (j : ℝ) * fiberPeriod s ∈ Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s) := by
      refine ⟨by linarith [hmem.1], ?_⟩
      have := (le_min_iff.mp hmem.2).2
      linarith
    rw [hωF htmem, shiftSymbol, AddCircle.liftIoc_coe_apply hωmem', fourier_fiberSgn_eq_exp hs]
    have hexp :
        Complex.exp (-Complex.I * (s : ℂ) * (ω : ℂ)) =
          Complex.exp (-Complex.I * (s : ℂ) * ((ω - (j : ℝ) * fiberPeriod s : ℝ) : ℂ)) := by
      have h1 := exp_shift_fiberPeriod hs (j : ℕ) (ω - (j : ℝ) * fiberPeriod s)
      have h2 : ω - (j : ℝ) * fiberPeriod s + (((j : ℕ) : ℤ) : ℝ) * fiberPeriod s = ω := by
        push_cast; ring
      rwa [h2] at h1
    rw [hexp]
  · simp

private lemma fiber_block_sum_ae {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (H : Fin (fiberCount s) → Fin (fiberCount s) → ℝ → ℂ)
    (g : Fin (fiberCount s) → L2C (fiberPeriod s)) (f : L2C (2 * Real.pi))
    (hg : ∀ j : Fin (fiberCount s),
      ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s))),
        (g j : AddCircle (fiberPeriod s) → ℂ) (t : AddCircle (fiberPeriod s)) =
          ∑ k : Fin (fiberCount s),
            if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
              H j k t * (f : AddCircle (2 * Real.pi) → ℂ)
                ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
            else 0) :
    ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      ((∑ j : Fin (fiberCount s), fiberIota hs hd j (g j) : L2C (2 * Real.pi)) :
          AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) =
        ∑ j : Fin (fiberCount s),
          if ω ∈ fiberInterval s j then
            ∑ k : Fin (fiberCount s),
              if ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s ≤ Real.pi then
                H j k (ω - (j : ℝ) * fiberPeriod s) *
                  (f : AddCircle (2 * Real.pi) → ℂ)
                    ((ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s : ℝ) :
                      AddCircle (2 * Real.pi))
              else 0
          else 0 := by
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hsum_j := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
    (lp_coeFn_finset_sum Finset.univ (fun j : Fin (fiberCount s) => fiberIota hs hd j (g j)))
  rw [htop] at hsum_j
  have hterm_j : ∀ j : Fin (fiberCount s),
      ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
        (fiberIota hs hd j (g j) : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) =
          if ω ∈ fiberInterval s j then
            ∑ k : Fin (fiberCount s),
              if ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s ≤ Real.pi then
                H j k (ω - (j : ℝ) * fiberPeriod s) *
                  (f : AddCircle (2 * Real.pi) → ℂ)
                    ((ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s : ℝ) :
                      AddCircle (2 * Real.pi))
              else 0
          else 0 := by
    intro j
    have hi := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
      (fiberIota_coeFn hs hd j (g j))
    rw [htop] at hi
    have hshift := (measurePreserving_add_right (volume : Measure ℝ)
      (-((j : ℝ) * fiberPeriod s))).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioc).mp (hg j))
    rw [ae_restrict_iff' measurableSet_Ioc] at hi ⊢
    filter_upwards [hi, hshift] with ω hωi hωs hωmem
    have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
    have hsub : ω + -((j : ℝ) * fiberPeriod s) = ω - (j : ℝ) * fiberPeriod s := by ring
    rw [hsub] at hωs
    rw [hωi hωmem, AddCircle.liftIoc_coe_apply hωmem']
    split_ifs with hmem
    · have htmem : ω - (j : ℝ) * fiberPeriod s ∈
          Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s) := by
        refine ⟨by linarith [hmem.1], ?_⟩
        have := (le_min_iff.mp hmem.2).2
        linarith
      exact hωs htmem
    · rfl
  have hall_j := ae_all_iff.mpr hterm_j
  filter_upwards [hsum_j, hall_j] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => h2 j

private lemma fiber_block_exists_mul {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi))
    (hBcomm : B.comp (shiftMulOp s) = (shiftMulOp s).comp B)
    (j k : Fin (fiberCount s)) :
    ∃ (h : AddCircle (fiberPeriod s) → ℂ), Measurable h ∧
      (∀ θ, ‖h θ‖ ≤ ‖(fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))‖) ∧
      ∀ g : L2C (fiberPeriod s),
        (((fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))) g :
            AddCircle (fiberPeriod s) → ℂ)
          =ᵐ[haarAddCircle (T := fiberPeriod s)]
          fun θ => h θ * (g : AddCircle (fiberPeriod s) → ℂ) θ := by
  let Bjk := (fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))
  have hcomm_sgn : Bjk.comp (fourierMulOp (fiberPeriod s) (fiberSgn s)) =
      (fourierMulOp (fiberPeriod s) (fiberSgn s)).comp Bjk := by
    ext g : 1
    have h1 := congrArg (fun L => L g) (shiftMulOp_comp_fiberIota hs hd k)
    have h2 := congrArg (fun L => L (fiberIota hs hd k g)) hBcomm
    have h3 := congrArg (fun L => L (B (fiberIota hs hd k g))) (fiberPi_comp_shiftMulOp hs hd j)
    simp only [Bjk, ContinuousLinearMap.comp_apply] at h1 h2 h3 ⊢
    rw [← h1, h2, h3]
  have hcomm1 : Bjk.comp (fourierMulOp (fiberPeriod s) 1) =
      (fourierMulOp (fiberPeriod s) 1).comp Bjk := by
    unfold fiberSgn at hcomm_sgn
    split_ifs at hcomm_sgn with hpos
    · exact (commute_fourierMulOp_neg_one_iff (fiberPeriod s) Bjk).mp hcomm_sgn
    · exact hcomm_sgn
  exact exists_bdd_mul_of_commute_fourierMulOp (fiberPeriod s) hcomm1

private lemma fiber_decomp_B_apply {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi)) (f : L2C (2 * Real.pi)) :
    B f = ∑ j : Fin (fiberCount s), fiberIota hs hd j
      (∑ k : Fin (fiberCount s),
        ((fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))) (fiberPi hs hd k f)) := by
  calc
    B f = ∑ j : Fin (fiberCount s), fiberIota hs hd j (fiberPi hs hd j (B f)) :=
          (fiber_sum_iota_pi hs hd (B f)).symm
    _ = ∑ j : Fin (fiberCount s), fiberIota hs hd j
          (fiberPi hs hd j (B (∑ k : Fin (fiberCount s),
            fiberIota hs hd k (fiberPi hs hd k f)))) := by
          rw [fiber_sum_iota_pi hs hd f]
    _ = ∑ j : Fin (fiberCount s), fiberIota hs hd j
          (∑ k : Fin (fiberCount s),
            ((fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))) (fiberPi hs hd k f)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_sum, ContinuousLinearMap.comp_apply]

private lemma fiber_row_sum_ae {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi))
    (h : Fin (fiberCount s) → Fin (fiberCount s) → AddCircle (fiberPeriod s) → ℂ)
    (hh_eq : ∀ j k (g : L2C (fiberPeriod s)),
      (((fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))) g :
          AddCircle (fiberPeriod s) → ℂ)
        =ᵐ[haarAddCircle (T := fiberPeriod s)]
        fun θ => h j k θ * (g : AddCircle (fiberPeriod s) → ℂ) θ)
    (f : L2C (2 * Real.pi)) (j : Fin (fiberCount s)) :
    ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s))),
      ((∑ k : Fin (fiberCount s),
          ((fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))) (fiberPi hs hd k f) :
          L2C (fiberPeriod s)) : AddCircle (fiberPeriod s) → ℂ) (t : AddCircle (fiberPeriod s)) =
        ∑ k : Fin (fiberCount s),
          if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
            h j k (t : AddCircle (fiberPeriod s)) *
              (f : AddCircle (2 * Real.pi) → ℂ)
                ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
          else 0 := by
  have hs1 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (lp_coeFn_finset_sum Finset.univ (fun k : Fin (fiberCount s) =>
      ((fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))) (fiberPi hs hd k f)))
  have hterm : ∀ k : Fin (fiberCount s),
      ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s))),
        (((fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))) (fiberPi hs hd k f) :
            AddCircle (fiberPeriod s) → ℂ) (t : AddCircle (fiberPeriod s)) =
          if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
            h j k (t : AddCircle (fiberPeriod s)) *
              (f : AddCircle (2 * Real.pi) → ℂ)
                ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
          else 0 := by
    intro k
    have he1 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
      (hh_eq j k (fiberPi hs hd k f))
    have he2 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp (fiberPi_coeFn hs hd k f)
    rw [ae_restrict_iff' measurableSet_Ioc] at he1 he2 ⊢
    filter_upwards [he1, he2] with t ht1 ht2 htmem
    rw [ht1 htmem, ht2 htmem, AddCircle.liftIoc_coe_apply htmem]
    split_ifs <;> simp
  have hall := ae_all_iff.mpr hterm
  filter_upwards [hs1, hall] with t ht1 ht2
  rw [ht1]
  exact Finset.sum_congr rfl fun k _ => ht2 k

private lemma isFiberMultiplier_of_commute_shiftMulOp {s : ℝ} (hs : s ≠ 0)
    (A : l2C →L[ℂ] l2C) (B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi))
    (hBA : ∀ v : l2C,
      (@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm (A v) =
        B ((@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm v))
    (hBcomm : B.comp (shiftMulOp s) = (shiftMulOp s).comp B) :
    IsFiberMultiplier s A := by
  have hd : Fact (0 < fiberPeriod s) := ⟨fiberPeriod_pos hs⟩
  choose h hh_meas hh_bdd hh_eq using fun j k => fiber_block_exists_mul hs hd B hBcomm j k
  let M : Fin (fiberCount s) → Fin (fiberCount s) → ℝ :=
    fun j k => ‖(fiberPi hs hd j).comp (B.comp (fiberIota hs hd k))‖
  have hM_le : ∀ j k, M j k ≤ ∑ j' : Fin (fiberCount s), ∑ k' : Fin (fiberCount s), M j' k' := by
    intro j k
    have h1 : M j k ≤ ∑ k' : Fin (fiberCount s), M j k' :=
      Finset.single_le_sum (f := M j) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    exact h1.trans (Finset.single_le_sum (f := fun j' => ∑ k', M j' k')
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  let H : Fin (fiberCount s) → Fin (fiberCount s) → ℝ → ℂ :=
    fun j k t => h j k (t : AddCircle (fiberPeriod s))
  refine ⟨H, fun j k => (hh_meas j k).comp (measurable_mkCircle (fiberPeriod s)),
    ⟨∑ j' : Fin (fiberCount s), ∑ k' : Fin (fiberCount s), M j' k',
      fun j k t => (hh_bdd j k _).trans (hM_le j k)⟩,
    fun v => ?_⟩
  let f : L2C (2 * Real.pi) :=
    (@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm v
  rw [hBA v, fiber_decomp_B_apply hs hd B f]
  exact fiber_block_sum_ae hs hd H _ f (fiber_row_sum_ae hs hd B h hh_eq f)

private lemma fiber_hOp_commute {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (m : AddCircle (fiberPeriod s) → ℂ) (hm : Measurable m) (C : ℝ) (hC : ∀ θ, ‖m θ‖ ≤ C)
    (j k : Fin (fiberCount s)) :
    ((fiberIota hs hd j).comp ((mulOp (fiberPeriod s) m hm C hC).comp (fiberPi hs hd k))).comp
        (shiftMulOp s) =
      (shiftMulOp s).comp
        ((fiberIota hs hd j).comp ((mulOp (fiberPeriod s) m hm C hC).comp (fiberPi hs hd k))) := by
  ext f : 1
  have h1 := congrArg (fun L => L f) (fiberPi_comp_shiftMulOp hs hd k)
  have h2 := congrArg (fun L => L (fiberPi hs hd k f))
    (mulOp_comm m (fun θ => fourier (fiberSgn s) θ) hm
      (fourier (fiberSgn s)).continuous.measurable C 1 hC
      (fun θ => by rw [fourier_apply]; exact (Circle.norm_coe _).le))
  have h3 := congrArg (fun L => L (mulOp (fiberPeriod s) m hm C hC (fiberPi hs hd k f)))
    (shiftMulOp_comp_fiberIota hs hd j)
  change fiberIota hs hd j (mulOp (fiberPeriod s) m hm C hC
      (fiberPi hs hd k (shiftMulOp s f))) =
    shiftMulOp s (fiberIota hs hd j (mulOp (fiberPeriod s) m hm C hC (fiberPi hs hd k f)))
  change fiberPi hs hd k (shiftMulOp s f) =
    fourierMulOp (fiberPeriod s) (fiberSgn s) (fiberPi hs hd k f) at h1
  change mulOp (fiberPeriod s) m hm C hC
      (fourierMulOp (fiberPeriod s) (fiberSgn s) (fiberPi hs hd k f)) =
    fourierMulOp (fiberPeriod s) (fiberSgn s)
      (mulOp (fiberPeriod s) m hm C hC (fiberPi hs hd k f)) at h2
  change shiftMulOp s (fiberIota hs hd j
      (mulOp (fiberPeriod s) m hm C hC (fiberPi hs hd k f))) =
    fiberIota hs hd j (fourierMulOp (fiberPeriod s) (fiberSgn s)
      (mulOp (fiberPeriod s) m hm C hC (fiberPi hs hd k f))) at h3
  rw [h1, h2, h3]

private lemma fiber_hOp_row_ae {s : ℝ} (hs : s ≠ 0) (hd : Fact (0 < fiberPeriod s))
    (H : Fin (fiberCount s) → Fin (fiberCount s) → ℝ → ℂ)
    (hH_meas : ∀ j k, Measurable (H j k)) (C : ℝ) (hC : ∀ j k t, ‖H j k t‖ ≤ C)
    (f : L2C (2 * Real.pi)) (j : Fin (fiberCount s)) :
    ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s))),
      ((∑ k : Fin (fiberCount s),
          mulOp (fiberPeriod s) (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) (H j k))
            (measurable_liftIoc (hH_meas j k)) C (fun _ => hC j k _) (fiberPi hs hd k f) :
          L2C (fiberPeriod s)) : AddCircle (fiberPeriod s) → ℂ) (t : AddCircle (fiberPeriod s)) =
        ∑ k : Fin (fiberCount s),
          if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
            H j k t * (f : AddCircle (2 * Real.pi) → ℂ)
              ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
          else 0 := by
  have hs1 := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
    (lp_coeFn_finset_sum Finset.univ (fun k : Fin (fiberCount s) =>
      mulOp (fiberPeriod s) (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) (H j k))
        (measurable_liftIoc (hH_meas j k)) C (fun _ => hC j k _) (fiberPi hs hd k f)))
  have hterm : ∀ k : Fin (fiberCount s),
      ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + fiberPeriod s))),
        (mulOp (fiberPeriod s) (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) (H j k))
            (measurable_liftIoc (hH_meas j k)) C (fun _ => hC j k _) (fiberPi hs hd k f) :
            AddCircle (fiberPeriod s) → ℂ) (t : AddCircle (fiberPeriod s)) =
          if t + (k : ℝ) * fiberPeriod s ≤ Real.pi then
            H j k t * (f : AddCircle (2 * Real.pi) → ℂ)
              ((t + (k : ℝ) * fiberPeriod s : ℝ) : AddCircle (2 * Real.pi))
          else 0 := by
    intro k
    have hm := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp
      (mulOp_coeFn (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) (H j k))
        (measurable_liftIoc (hH_meas j k)) C (fun _ => hC j k _) (fiberPi hs hd k f))
    have hp := (ae_eq_iff_Ioc (T := fiberPeriod s) (-Real.pi) _ _).mp (fiberPi_coeFn hs hd k f)
    rw [ae_restrict_iff' measurableSet_Ioc] at hm hp ⊢
    filter_upwards [hm, hp] with t htm htp htmem
    rw [htm htmem, htp htmem, AddCircle.liftIoc_coe_apply htmem, AddCircle.liftIoc_coe_apply htmem]
    split_ifs <;> simp
  have hall := ae_all_iff.mpr hterm
  filter_upwards [hs1, hall] with t ht1 ht2
  rw [ht1]
  exact Finset.sum_congr rfl fun k _ => ht2 k

private lemma commute_shiftMulOp_of_isFiberMultiplier {s : ℝ} (hs : s ≠ 0)
    (A : l2C →L[ℂ] l2C) (B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi))
    (hBA : ∀ f : L2C (2 * Real.pi),
      (@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm (A (fourierCLM f)) =
        B f)
    (hfib : IsFiberMultiplier s A) :
    B.comp (shiftMulOp s) = (shiftMulOp s).comp B := by
  have hd : Fact (0 < fiberPeriod s) := ⟨fiberPeriod_pos hs⟩
  rcases hfib with ⟨H, hH_meas, ⟨C, hC⟩, hA_eq⟩
  let hOp : Fin (fiberCount s) → Fin (fiberCount s) →
      L2C (fiberPeriod s) →L[ℂ] L2C (fiberPeriod s) :=
    fun j k => mulOp (fiberPeriod s) (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) (H j k))
      (measurable_liftIoc (hH_meas j k)) C (fun _ => hC j k _)
  let B' : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi) :=
    ∑ j : Fin (fiberCount s), ∑ k : Fin (fiberCount s),
      (fiberIota hs hd j).comp ((hOp j k).comp (fiberPi hs hd k))
  have hBB' : B = B' := by
    ext f : 1
    apply Lp.ext
    have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop]
    have hLHS : ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
        (B f : AddCircle (2 * Real.pi) → ℂ) (ω : AddCircle (2 * Real.pi)) =
          ∑ j : Fin (fiberCount s),
            if ω ∈ fiberInterval s j then
              ∑ k : Fin (fiberCount s),
                if ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s ≤ Real.pi then
                  H j k (ω - (j : ℝ) * fiberPeriod s) *
                    (f : AddCircle (2 * Real.pi) → ℂ)
                      ((ω - (j : ℝ) * fiberPeriod s + (k : ℝ) * fiberPeriod s : ℝ) :
                        AddCircle (2 * Real.pi))
                else 0
            else 0 := by
      have hf : (@fourierBasis (2 * Real.pi) ⟨mul_pos two_pos Real.pi_pos⟩).repr.symm
          (fourierCLM f) = f := by simp [fourierCLM]
      have h := hA_eq (fourierCLM f)
      rw [hBA f, hf] at h
      exact h
    have hB'f : B' f = ∑ j : Fin (fiberCount s),
        fiberIota hs hd j (∑ k : Fin (fiberCount s), hOp j k (fiberPi hs hd k f)) := by
      simp only [B', sum_apply, ContinuousLinearMap.comp_apply, map_sum]
    rw [hB'f]
    have hRHS := fiber_block_sum_ae hs hd H _ f (fiber_hOp_row_ae hs hd H hH_meas C hC f)
    filter_upwards [hLHS, hRHS] with ω h1 h2
    rw [h1, h2]
  rw [hBB']
  ext f : 1
  simp only [B', ContinuousLinearMap.comp_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hjk := fiber_hOp_commute hs hd (AddCircle.liftIoc (fiberPeriod s) (-Real.pi) (H j k))
    (measurable_liftIoc (hH_meas j k)) C (fun _ => hC j k _) j k
  simpa [hOp, ContinuousLinearMap.comp_apply] using congrArg (fun L => L f) hjk

private lemma commute_iff_isFiberMultiplier {s : ℝ} (hs : s ≠ 0) {T : l2C →L[ℂ] l2C}
    (hT : IsFractionalTranslation s T) (A : l2C →L[ℂ] l2C) :
    A.comp T = T.comp A ↔ IsFiberMultiplier s A := by
  have hTeq : T = fracTransOp s :=
    isFractionalTranslation_unique hT (fracTransOp_isFractionalTranslation s)
  subst hTeq
  let B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi) :=
    fourierCLM.symm.toContinuousLinearMap.comp (A.comp fourierCLM.toContinuousLinearMap)
  have hcomm_iff : A.comp (fracTransOp s) = (fracTransOp s).comp A ↔
      B.comp (shiftMulOp s) = (shiftMulOp s).comp B := by
    constructor
    · intro h
      ext f : 1
      have := congrArg (fun L => L (fourierCLM f)) h
      simp only [ContinuousLinearMap.comp_apply, fracTransOp,
        ContinuousLinearEquiv.coe_coe] at this
      have := congrArg fourierCLM.symm this
      simpa [B, ContinuousLinearMap.comp_apply] using this
    · intro h
      ext v : 1
      have := congrArg (fun L => L (fourierCLM.symm v)) h
      simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at this
      have := congrArg fourierCLM this
      simpa [fracTransOp, ContinuousLinearMap.comp_apply] using this
  rw [hcomm_iff]
  refine ⟨isFiberMultiplier_of_commute_shiftMulOp hs A B (fun v => by simp [B, fourierCLM]),
    commute_shiftMulOp_of_isFiberMultiplier hs A B (fun f => by simp [B, fourierCLM])⟩

private lemma isFiberMultiplier_iff_isFourierMultiplier_of_le_one {s : ℝ}
    (hs0 : 0 < |s|) (hs1 : |s| ≤ 1) (A : l2C →L[ℂ] l2C) :
    IsFiberMultiplier s A ↔ IsFourierMultiplier A := by
  have hcount : fiberCount s = 1 := by
    unfold fiberCount
    exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hs1)) (Nat.ceil_pos.mpr hs0)
  have hd_ge : 2 * Real.pi ≤ fiberPeriod s := by
    unfold fiberPeriod
    rw [le_div_iff₀ hs0]
    nlinarith [Real.pi_pos]
  have hint0 : ∀ j : Fin (fiberCount s), fiberInterval s j = Set.Ioc (-Real.pi) Real.pi := by
    intro j
    have hj0 : (j : ℕ) = 0 := by omega
    unfold fiberInterval
    rw [hj0]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    rw [min_eq_left (by linarith)]
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let j0 : Fin (fiberCount s) := ⟨0, by omega⟩
  have hsum1 : ∀ F : Fin (fiberCount s) → ℂ, (∑ j : Fin (fiberCount s), F j) = F j0 := by
    intro F
    rw [Finset.sum_eq_single j0]
    · intro j _ hj; exfalso; apply hj; apply Fin.ext; omega
    · intro h; exact absurd (Finset.mem_univ j0) h
  constructor
  · rintro ⟨H, hH_meas, ⟨C, hC⟩, hA⟩
    let m : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (H j0 j0)
    refine ⟨m, measurable_liftIoc (hH_meas j0 j0), ⟨C, fun θ => hC j0 j0 _⟩, fun v => ?_⟩
    rw [ae_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop]
    have hAv := hA v
    rw [ae_restrict_iff' measurableSet_Ioc] at hAv ⊢
    filter_upwards [hAv] with ω hω hωmem
    have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
    rw [hω hωmem, hsum1, hint0 j0, if_pos hωmem, hsum1]
    have hj0val : (j0 : ℝ) = 0 := by simp [j0]
    simp only [hj0val, zero_mul, sub_zero, add_zero, hωmem.2, ↓reduceIte, m,
      AddCircle.liftIoc_coe_apply hωmem']
  · rintro ⟨m, hm_meas, ⟨C, hC⟩, hA⟩
    let H : Fin (fiberCount s) → Fin (fiberCount s) → ℝ → ℂ :=
      fun _ _ t => m (t : AddCircle (2 * Real.pi))
    refine ⟨H, fun _ _ => hm_meas.comp (measurable_mkCircle (2 * Real.pi)),
      ⟨C, fun _ _ t => hC _⟩, fun v => ?_⟩
    have hAv := (ae_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _).mp (hA v)
    rw [htop] at hAv
    rw [ae_restrict_iff' measurableSet_Ioc] at hAv ⊢
    filter_upwards [hAv] with ω hω hωmem
    rw [hω hωmem, hsum1, hint0 j0, if_pos hωmem, hsum1]
    simp [H, hωmem.2]

private lemma compMPCLM_map_smul {T : ℝ} [Fact (0 < T)] (φ : AddCircle T → AddCircle T)
    (hφ : MeasurePreserving φ (haarAddCircle (T := T)) (haarAddCircle (T := T)))
    (c : ℂ) (f : L2C T) :
    Lp.compMeasurePreserving φ hφ (c • f) = c • Lp.compMeasurePreserving φ hφ f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) hφ,
    hφ.quasiMeasurePreserving.ae (Lp.coeFn_smul c f),
    Lp.coeFn_smul c (Lp.compMeasurePreserving φ hφ f),
    Lp.coeFn_compMeasurePreserving f hφ] with θ h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

private lemma compMPCLM_bound {T : ℝ} [Fact (0 < T)] (φ : AddCircle T → AddCircle T)
    (hφ : MeasurePreserving φ (haarAddCircle (T := T)) (haarAddCircle (T := T))) (f : L2C T) :
    ‖Lp.compMeasurePreserving φ hφ f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  have h1 : eLpNorm (Lp.compMeasurePreserving φ hφ f : AddCircle T → ℂ) 2
      (haarAddCircle (T := T)) =
      eLpNorm ((f : AddCircle T → ℂ) ∘ φ) 2 (haarAddCircle (T := T)) :=
    eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f hφ)
  rw [h1, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hφ]

private def compMPCLM {T : ℝ} [Fact (0 < T)] (φ : AddCircle T → AddCircle T)
    (hφ : MeasurePreserving φ (haarAddCircle (T := T)) (haarAddCircle (T := T))) :
    L2C T →L[ℂ] L2C T :=
  LinearMap.mkContinuous
    { toFun := fun f => Lp.compMeasurePreserving φ hφ f
      map_add' := fun f g => (Lp.compMeasurePreserving φ hφ).map_add f g
      map_smul' := compMPCLM_map_smul φ hφ }
    1
    (compMPCLM_bound φ hφ)

private lemma compMPCLM_coeFn {T : ℝ} [Fact (0 < T)] (φ : AddCircle T → AddCircle T)
    (hφ : MeasurePreserving φ (haarAddCircle (T := T)) (haarAddCircle (T := T))) (f : L2C T) :
    (compMPCLM φ hφ f : AddCircle T → ℂ) =ᵐ[haarAddCircle (T := T)]
      (f : AddCircle T → ℂ) ∘ φ :=
  Lp.coeFn_compMeasurePreserving f hφ

private lemma swap_involution_mp {d : ℝ} (hd_pos : 0 < d) (hd_lt : d < 2 * Real.pi) :
    let ε := min (d / 2) (Real.pi - d / 2)
    let IL := Set.Ioo (-d / 2 - ε / 2) (-d / 2 + ε / 2)
    let IR := Set.Ioo (d / 2 - ε / 2) (d / 2 + ε / 2)
    let σ : ℝ → ℝ := fun ω => if ω ∈ IL then ω + d else if ω ∈ IR then ω - d else ω
    MeasurePreserving σ
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  intro ε IL IR σ
  have hε1 : ε ≤ d / 2 := min_le_left _ _
  have hε2 : ε ≤ Real.pi - d / 2 := min_le_right _ _
  have hIL_sub : IL ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun ω hω => ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hIR_sub : IR ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun ω hω => ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hdisj : Disjoint IL IR := by
    rw [Set.disjoint_left]; intro ω hL hR; linarith [hL.2, hR.1]
  have hIL_shift : ∀ ω, ω ∈ IL ↔ ω + d ∈ IR := by
    intro ω; simp only [IL, IR, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hIR_shift : ∀ ω, ω ∈ IR ↔ ω - d ∈ IL := by
    intro ω; simp only [IL, IR, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hσ_meas : Measurable σ :=
    Measurable.ite measurableSet_Ioo (measurable_id.add measurable_const)
      (Measurable.ite measurableSet_Ioo (measurable_id.sub measurable_const) measurable_id)
  refine ⟨hσ_meas, ?_⟩
  ext E hE
  rw [Measure.map_apply hσ_meas hE, Measure.restrict_apply (hσ_meas hE),
    Measure.restrict_apply hE]
  let I := Set.Ioc (-Real.pi) Real.pi
  let IC := I \ (IL ∪ IR)
  have hpart : ∀ S : Set ℝ, S ∩ I = (S ∩ IL) ∪ (S ∩ IR) ∪ (S ∩ IC) := by
    intro S; ext ω
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, IC]
    constructor
    · intro ⟨hS, hI⟩
      by_cases hL : ω ∈ IL
      · exact Or.inl (Or.inl ⟨hS, hL⟩)
      · by_cases hR : ω ∈ IR
        · exact Or.inl (Or.inr ⟨hS, hR⟩)
        · exact Or.inr ⟨hS, hI, by tauto⟩
    · rintro ((⟨hS, hL⟩ | ⟨hS, hR⟩) | ⟨hS, hI, _⟩)
      · exact ⟨hS, hIL_sub hL⟩
      · exact ⟨hS, hIR_sub hR⟩
      · exact ⟨hS, hI⟩
  have hsplit : ∀ S : Set ℝ, MeasurableSet S →
      volume (S ∩ I) = volume (S ∩ IL) + volume (S ∩ IR) + volume (S ∩ IC) := by
    intro S hS
    rw [hpart S]
    have h12 : Disjoint (S ∩ IL) (S ∩ IR) :=
      hdisj.mono Set.inter_subset_right Set.inter_subset_right
    have h123 : Disjoint ((S ∩ IL) ∪ (S ∩ IR)) (S ∩ IC) := by
      rw [Set.disjoint_left]
      rintro ω (⟨_, hL⟩ | ⟨_, hR⟩) ⟨_, _, hnot⟩
      · exact hnot (Or.inl hL)
      · exact hnot (Or.inr hR)
    rw [measure_union h123
      (hS.inter (measurableSet_Ioc.diff (measurableSet_Ioo.union measurableSet_Ioo))),
      measure_union h12 (hS.inter measurableSet_Ioo)]
  rw [hsplit (σ ⁻¹' E) (hσ_meas hE), hsplit E hE]
  have hpreL : σ ⁻¹' E ∩ IL = (fun ω => ω + d) ⁻¹' (E ∩ IR) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro ⟨hEω, hL⟩
      dsimp [σ] at hEω; rw [if_pos hL] at hEω
      exact ⟨hEω, (hIL_shift ω).mp hL⟩
    · intro ⟨hEω, hR⟩
      have hL : ω ∈ IL := (hIL_shift ω).mpr hR
      refine ⟨?_, hL⟩; dsimp [σ]; rwa [if_pos hL]
  have hpreR : σ ⁻¹' E ∩ IR = (fun ω => ω - d) ⁻¹' (E ∩ IL) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro ⟨hEω, hR⟩
      have hnL : ω ∉ IL := Set.disjoint_right.mp hdisj hR
      dsimp [σ] at hEω; rw [if_neg hnL, if_pos hR] at hEω
      exact ⟨hEω, (hIR_shift ω).mp hR⟩
    · intro ⟨hEω, hL⟩
      have hR : ω ∈ IR := (hIR_shift ω).mpr hL
      have hnL : ω ∉ IL := Set.disjoint_right.mp hdisj hR
      refine ⟨?_, hR⟩; dsimp [σ]; rwa [if_neg hnL, if_pos hR]
  have hpreC : σ ⁻¹' E ∩ IC = E ∩ IC := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_union, IC]
    constructor
    · intro ⟨hEω, hI, hnot⟩
      dsimp [σ] at hEω
      rw [if_neg (fun h => hnot (Or.inl h)), if_neg (fun h => hnot (Or.inr h))] at hEω
      exact ⟨hEω, hI, hnot⟩
    · intro ⟨hEω, hI, hnot⟩
      refine ⟨?_, hI, hnot⟩; dsimp [σ]
      rwa [if_neg (fun h => hnot (Or.inl h)), if_neg (fun h => hnot (Or.inr h))]
  rw [hpreL, hpreR, hpreC]
  have hm1 : volume ((fun ω => ω + d) ⁻¹' (E ∩ IR)) = volume (E ∩ IR) :=
    (measurePreserving_add_right volume d).measure_preimage
      (hE.inter measurableSet_Ioo).nullMeasurableSet
  have hm2 : volume ((fun ω => ω - d) ⁻¹' (E ∩ IL)) = volume (E ∩ IL) := by
    have : (fun ω : ℝ => ω - d) = (fun ω : ℝ => ω + (-d)) := by funext ω; ring
    rw [this]
    exact (measurePreserving_add_right volume (-d)).measure_preimage
      (hE.inter measurableSet_Ioo).nullMeasurableSet
  rw [hm1, hm2, add_comm (volume (E ∩ IR)) (volume (E ∩ IL))]

private lemma liftIoc_mp_of_Ioc_mp (σ : ℝ → ℝ)
    (hσ_mp : MeasurePreserving σ
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    MeasurePreserving
      (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun ω => (σ ω : AddCircle (2 * Real.pi))))
      (haarAddCircle (T := 2 * Real.pi)) (haarAddCircle (T := 2 * Real.pi)) := by
  let σCircle := AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
    (fun ω => (σ ω : AddCircle (2 * Real.pi)))
  have hσCircle_meas : Measurable σCircle := by
    have heq : σCircle = fun θ =>
        (σ ((AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi) θ :
          ↥(Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) : ℝ) : AddCircle (2 * Real.pi)) := rfl
    rw [heq]
    exact (measurable_mkCircle (2 * Real.pi)).comp
      (hσ_mp.measurable.comp (measurable_subtype_coe.comp
        (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).measurable))
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  refine ⟨hσCircle_meas, ?_⟩
  have hTne : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
  have hTfin : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmp_mk := measurePreserving_mk_haar (2 * Real.pi) (-Real.pi)
  rw [htop] at hmp_mk
  have hsmul : Measure.map σCircle (ENNReal.ofReal (2 * Real.pi) •
      haarAddCircle (T := 2 * Real.pi)) =
      ENNReal.ofReal (2 * Real.pi) • haarAddCircle (T := 2 * Real.pi) := by
    rw [← hmp_mk.map_eq, Measure.map_map hσCircle_meas (measurable_mkCircle (2 * Real.pi))]
    have hcomp : σCircle ∘ (fun ω : ℝ => (ω : AddCircle (2 * Real.pi)))
        =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
        (fun ω : ℝ => (ω : AddCircle (2 * Real.pi))) ∘ σ := by
      change ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), _
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun ω hω => ?_
      have hω' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hω
      simp only [Function.comp_apply, σCircle, AddCircle.liftIoc_coe_apply hω']
    rw [Measure.map_congr hcomp,
      ← Measure.map_map (measurable_mkCircle (2 * Real.pi)) hσ_mp.measurable,
      hσ_mp.map_eq, hmp_mk.map_eq]
  ext E hE
  have h1 := congrArg (fun μ : Measure (AddCircle (2 * Real.pi)) => μ E) hsmul
  rw [Measure.map_apply hσCircle_meas hE, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul] at h1
  rw [Measure.map_apply hσCircle_meas hE]
  exact (ENNReal.mul_right_inj hTne hTfin).mp h1

private lemma odd_swap_preservesRealSignals (σ : ℝ → ℝ)
    (hσ_neg : ∀ ω, σ (-ω) = -σ ω)
    (hσCircle_mp : MeasurePreserving
      (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun ω => (σ ω : AddCircle (2 * Real.pi))))
      (haarAddCircle (T := 2 * Real.pi)) (haarAddCircle (T := 2 * Real.pi))) :
    PreservesRealSignals
      (fourierCLM.toContinuousLinearMap.comp
        ((compMPCLM _ hσCircle_mp).comp fourierCLM.symm.toContinuousLinearMap)) := by
  let σCircle := AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
    (fun ω => (σ ω : AddCircle (2 * Real.pi)))
  let B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi) := compMPCLM σCircle hσCircle_mp
  let A : l2C →L[ℂ] l2C :=
    fourierCLM.toContinuousLinearMap.comp (B.comp fourierCLM.symm.toContinuousLinearMap)
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  intro v hv i
  let f : L2C (2 * Real.pi) := fourierCLM.symm v
  have hsum : HasSum (fun j : ℤ => v j • fourierBasis (T := 2 * Real.pi) j) f := by
    simpa [f, fourierCLM] using (fourierBasis (T := 2 * Real.pi)).hasSum_repr f
  let L : L2C (2 * Real.pi) →L[ℂ] ℂ :=
    (evalCoordCLM i).comp (fourierCLM.toContinuousLinearMap.comp B)
  have hLsum : HasSum (fun j : ℤ => v j * L (fourierBasis (T := 2 * Real.pi) j)) (A v i) := by
    have h := hsum.mapL L
    have hterm : ∀ j : ℤ, L (v j • fourierBasis (T := 2 * Real.pi) j) =
        v j * L (fourierBasis (T := 2 * Real.pi) j) := fun j => by rw [map_smul, smul_eq_mul]
    have hLf : L f = A v i := rfl
    simp only [hterm, hLf] at h
    exact h
  have hLreal : ∀ j : ℤ, (L (fourierBasis (T := 2 * Real.pi) j)).im = 0 := by
    intro j
    change (fourierBasis.repr (B (fourierBasis j)) i).im = 0
    rw [fourierBasis_repr]
    have hae : (B (fourierBasis j) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haarAddCircle]
        fun θ => fourier j (σCircle θ) := by
      filter_upwards [compMPCLM_coeFn σCircle hσCircle_mp (fourierBasis j),
        hσCircle_mp.quasiMeasurePreserving.ae (fourierBasis_coeFn (T := 2 * Real.pi) j)]
        with θ h1 h2
      rw [h1, Function.comp_apply, h2]
    rw [fourierCoeff_congr_ae hae, fourierCoeff_eq_intervalIntegral _ i (-Real.pi), htop]
    let φ : ℝ → ℂ := fun ω =>
      fourier (-i) (ω : AddCircle (2 * Real.pi)) *
        fourier j (σ ω : AddCircle (2 * Real.pi))
    have hint_eq :
        (∫ ω in (-Real.pi)..Real.pi,
          fourier (-i) (ω : AddCircle (2 * Real.pi)) •
            fourier j (σCircle (ω : AddCircle (2 * Real.pi)))) =
        ∫ ω in (-Real.pi)..Real.pi, φ ω := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun ω hω => ?_
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hω
      have hω' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hω
      simp [φ, σCircle, AddCircle.liftIoc_coe_apply hω', smul_eq_mul]
    rw [hint_eq]
    have hconj_int : starRingEnd ℂ (∫ ω in (-Real.pi)..Real.pi, φ ω) =
        ∫ ω in (-Real.pi)..Real.pi, φ ω := by
      have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hφ_conj : ∀ ω : ℝ, starRingEnd ℂ (φ ω) = φ (-ω) := by
        intro ω
        simp only [φ, fourier_coe_apply, hσ_neg, map_mul, ← Complex.exp_conj]
        congr 1 <;> congr 1
        · simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
            map_intCast, Complex.conj_ofNat, Complex.ofReal_neg]
          ring
        · simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
            map_intCast, Complex.conj_ofNat, Complex.ofReal_neg]
          ring
      calc
        starRingEnd ℂ (∫ ω in (-Real.pi)..Real.pi, φ ω)
            = starRingEnd ℂ (∫ ω in Set.Ioc (-Real.pi) Real.pi, φ ω) := by
              rw [intervalIntegral.integral_of_le hle]
        _ = ∫ ω in Set.Ioc (-Real.pi) Real.pi, starRingEnd ℂ (φ ω) :=
              (integral_conj (f := φ)).symm
        _ = ∫ ω in (-Real.pi)..Real.pi, φ (-ω) := by
              rw [← intervalIntegral.integral_of_le hle]
              exact intervalIntegral.integral_congr fun ω _ => hφ_conj ω
        _ = ∫ ω in (-Real.pi)..Real.pi, φ ω := by
              simp [intervalIntegral.integral_comp_neg]
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    have him0 : (∫ ω in (-Real.pi)..Real.pi, φ ω).im = 0 :=
      Complex.conj_eq_iff_im.mp hconj_int
    rw [him0, mul_zero]
  have him : HasSum (fun _ : ℤ => (0 : ℝ)) (A v i).im := by
    have h := hLsum.mapL Complex.imCLM
    have hz : ∀ j : ℤ, Complex.imCLM (v j * L (fourierBasis (T := 2 * Real.pi) j)) = 0 := by
      intro j
      rw [Complex.imCLM_apply, Complex.mul_im, hv j, hLreal j]
      ring
    have hzero : (fun j : ℤ => Complex.imCLM (v j * L (fourierBasis (T := 2 * Real.pi) j))) =
        fun _ : ℤ => (0 : ℝ) := funext hz
    rw [hzero] at h
    exact h
  exact him.unique hasSum_zero

private lemma exists_nonFourier_real_commuting {s : ℝ} (hs1 : 1 < |s|) {T : l2C →L[ℂ] l2C}
    (hT : IsFractionalTranslation s T) :
    ∃ A : l2C →L[ℂ] l2C,
      PreservesRealSignals A ∧ A.comp T = T.comp A ∧ ¬ IsFourierMultiplier A := by
  have hs0 : s ≠ 0 := abs_pos.mp (lt_trans zero_lt_one hs1)
  have hTeq : T = fracTransOp s :=
    isFractionalTranslation_unique hT (fracTransOp_isFractionalTranslation s)
  subst hTeq
  let d : ℝ := fiberPeriod s
  have hd_pos : 0 < d := fiberPeriod_pos hs0
  have hd_lt : d < 2 * Real.pi := by
    unfold d fiberPeriod
    rw [div_lt_iff₀ (abs_pos.mpr hs0)]
    nlinarith [Real.pi_pos]
  let ε : ℝ := min (d / 2) (Real.pi - d / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  let IL : Set ℝ := Set.Ioo (-d / 2 - ε / 2) (-d / 2 + ε / 2)
  let IR : Set ℝ := Set.Ioo (d / 2 - ε / 2) (d / 2 + ε / 2)
  have hε1 : ε ≤ d / 2 := min_le_left _ _
  have hε2 : ε ≤ Real.pi - d / 2 := min_le_right _ _
  have hIL_sub : IL ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun ω hω => ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hIR_sub : IR ⊆ Set.Ioc (-Real.pi) Real.pi :=
    fun ω hω => ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hdisj : Disjoint IL IR := by
    rw [Set.disjoint_left]; intro ω hL hR; linarith [hL.2, hR.1]
  have hIL_shift : ∀ ω, ω ∈ IL ↔ ω + d ∈ IR := by
    intro ω; simp only [IL, IR, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hIR_shift : ∀ ω, ω ∈ IR ↔ ω - d ∈ IL := by
    intro ω; simp only [IL, IR, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hneg_IL : ∀ ω, -ω ∈ IL ↔ ω ∈ IR := by
    intro ω; simp only [IL, IR, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hneg_IR : ∀ ω, -ω ∈ IR ↔ ω ∈ IL := by
    intro ω; simp only [IL, IR, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  let σ : ℝ → ℝ := fun ω => if ω ∈ IL then ω + d else if ω ∈ IR then ω - d else ω
  have hσ_neg : ∀ ω, σ (-ω) = -σ ω := by
    intro ω; dsimp [σ]
    by_cases hL : ω ∈ IL
    · have hnotR : ω ∉ IR := Set.disjoint_left.mp hdisj hL
      rw [if_pos hL, if_neg (by rwa [hneg_IL]), if_pos ((hneg_IR ω).mpr hL)]; ring
    · by_cases hR : ω ∈ IR
      · rw [if_neg hL, if_pos hR, if_pos ((hneg_IL ω).mpr hR)]; ring
      · rw [if_neg hL, if_neg hR, if_neg (by rwa [hneg_IL]), if_neg (by rwa [hneg_IR])]
  have hσ_mem : ∀ ω ∈ Set.Ioc (-Real.pi) Real.pi, σ ω ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro ω hω; dsimp [σ]
    split_ifs with hL hR
    · exact hIR_sub ((hIL_shift ω).mp hL)
    · exact hIL_sub ((hIR_shift ω).mp hR)
    · exact hω
  have hσ_mp : MeasurePreserving σ
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    swap_involution_mp hd_pos hd_lt
  let σCircle : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
    AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun ω => (σ ω : AddCircle (2 * Real.pi)))
  have hσCircle_mp : MeasurePreserving σCircle (haarAddCircle (T := 2 * Real.pi))
      (haarAddCircle (T := 2 * Real.pi)) :=
    liftIoc_mp_of_Ioc_mp σ hσ_mp
  let B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi) := compMPCLM σCircle hσCircle_mp
  let A : l2C →L[ℂ] l2C :=
    fourierCLM.toContinuousLinearMap.comp (B.comp fourierCLM.symm.toContinuousLinearMap)
  have htop : -Real.pi + 2 * Real.pi = Real.pi := by ring
  refine ⟨A, odd_swap_preservesRealSignals σ hσ_neg hσCircle_mp, ?_, ?_⟩
  · have hBcomm : B.comp (shiftMulOp s) = (shiftMulOp s).comp B := by
      ext f : 1
      apply Lp.ext
      have hL1 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
        (compMPCLM_coeFn σCircle hσCircle_mp (shiftMulOp s f))
      have hL2 := (ae_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _).mp
        (hσCircle_mp.quasiMeasurePreserving.ae (shiftMulOp_coeFn s f))
      have hR1 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
        (shiftMulOp_coeFn s (B f))
      have hR2 := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
        (compMPCLM_coeFn σCircle hσCircle_mp f)
      rw [htop] at hL1 hL2 hR1 hR2
      rw [ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi), htop, ae_restrict_iff' measurableSet_Ioc]
      rw [ae_restrict_iff' measurableSet_Ioc] at hL1 hL2 hR1 hR2
      filter_upwards [hL1, hL2, hR1, hR2] with ω hωL1 hωL2 hωR1 hωR2 hωmem
      have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
      have hσωmem' : σ ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
        simpa [htop] using hσ_mem ω hωmem
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at hωL1 hωL2 hωR1 hωR2 ⊢
      rw [hωL1 hωmem, hωL2 hωmem, hωR1 hωmem, hωR2 hωmem]
      congr 1
      simp only [σCircle, shiftSymbol, AddCircle.liftIoc_coe_apply hωmem',
        AddCircle.liftIoc_coe_apply hσωmem']
      dsimp [σ]
      split_ifs with hL hR
      · simpa using exp_shift_fiberPeriod hs0 1 ω
      · have : ω - d = ω + ((-1 : ℤ) : ℝ) * fiberPeriod s := by push_cast; ring
        rw [this]
        exact exp_shift_fiberPeriod hs0 (-1) ω
      · rfl
    ext v : 1
    have := congrArg (fun L => L (fourierCLM.symm v)) hBcomm
    simp only [ContinuousLinearMap.comp_apply] at this
    have := congrArg fourierCLM this
    simpa [A, fracTransOp, ContinuousLinearMap.comp_apply] using this
  · rintro ⟨m, hm_meas, ⟨C, hC⟩, hAm⟩
    let fIL_fn : AddCircle (2 * Real.pi) → ℂ :=
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (IL.indicator (fun _ => (1 : ℂ)))
    have hfIL_mem : MemLp fIL_fn 2 (haarAddCircle (T := 2 * Real.pi)) :=
      MemLp.of_bound
        (measurable_liftIoc (measurable_const.indicator measurableSet_Ioo)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun θ => by
          simp only [fIL_fn, AddCircle.liftIoc, Function.comp_apply, Set.domRestrict_apply]
          by_cases h : (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ : ℝ) ∈ IL <;> simp [h])
    let fIL : L2C (2 * Real.pi) := hfIL_mem.toLp fIL_fn
    have hB_eq : ∀ᵐ (θ : AddCircle (2 * Real.pi)) ∂haarAddCircle (T := 2 * Real.pi),
        (B fIL : AddCircle (2 * Real.pi) → ℂ) θ =
          m θ * (fIL : AddCircle (2 * Real.pi) → ℂ) θ := by
      simpa [A, fourierCLM] using hAm (fourierCLM fIL)
    have h1 := (ae_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _).mp hB_eq
    have hL := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp
      (compMPCLM_coeFn σCircle hσCircle_mp fIL)
    have hL2 := (ae_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _).mp
      (hσCircle_mp.quasiMeasurePreserving.ae hfIL_mem.coeFn_toLp)
    have hR := (ae_eq_iff_Ioc (T := 2 * Real.pi) (-Real.pi) _ _).mp hfIL_mem.coeFn_toLp
    rw [htop] at h1 hL hL2 hR
    have hIR_zero : volume IR = 0 := by
      have hae : ∀ᵐ (ω : ℝ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), ω ∉ IR := by
        rw [ae_restrict_iff' measurableSet_Ioc] at h1 hL hL2 hR ⊢
        filter_upwards [h1, hL, hL2, hR] with ω hω1 hω2 hω3 hω4 hωmem hωIR
        have hωmem' : ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by simpa [htop] using hωmem
        have hωnotL : ω ∉ IL := Set.disjoint_right.mp hdisj hωIR
        have hσωIL : σ ω ∈ IL := by
          dsimp [σ]; rw [if_neg hωnotL, if_pos hωIR]; exact (hIR_shift ω).mp hωIR
        have hσωmem' : σ ω ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          simpa [htop] using hIL_sub hσωIL
        have heq := hω1 hωmem
        rw [hω2 hωmem, Function.comp_apply, hω3 hωmem, hω4 hωmem] at heq
        simp only [σCircle, fIL_fn, AddCircle.liftIoc_coe_apply hωmem',
          AddCircle.liftIoc_coe_apply hσωmem', Set.indicator_of_mem hσωIL,
          Set.indicator_of_notMem hωnotL, mul_zero] at heq
        exact one_ne_zero heq
      have hnull : volume.restrict (Set.Ioc (-Real.pi) Real.pi) IR = 0 := by
        have h := ae_iff.mp hae
        have hset : {ω : ℝ | ¬ ω ∉ IR} = IR := by ext ω; simp
        rwa [hset] at h
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIR_sub] at hnull
      exact hnull
    have hIR_pos : 0 < volume IR := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hIR_pos.ne' hIR_zero

private lemma simultaneous_commutant_iff (A : l2C →L[ℂ] l2C) :
    (∀ (s : ℝ) (T : l2C →L[ℂ] l2C), IsFractionalTranslation s T → A.comp T = T.comp A) ↔
      IsFourierMultiplier A := by
  constructor
  · intro hall
    have h1 := hall 1 (fracTransOp 1) (fracTransOp_isFractionalTranslation 1)
    have hfib := (commute_iff_isFiberMultiplier one_ne_zero
      (fracTransOp_isFractionalTranslation 1) A).mp h1
    exact (isFiberMultiplier_iff_isFourierMultiplier_of_le_one
      (by norm_num) (by norm_num) A).mp hfib
  · rintro ⟨m, hm_meas, ⟨C, hC⟩, hAm⟩ s T hT
    have hTeq : T = fracTransOp s :=
      isFractionalTranslation_unique hT (fracTransOp_isFractionalTranslation s)
    subst hTeq
    let B : L2C (2 * Real.pi) →L[ℂ] L2C (2 * Real.pi) :=
      fourierCLM.symm.toContinuousLinearMap.comp (A.comp fourierCLM.toContinuousLinearMap)
    have hB_eq : B = mulOp (2 * Real.pi) m hm_meas C hC := by
      ext f : 1
      apply Lp.ext
      have h1 : ∀ᵐ (θ : AddCircle (2 * Real.pi)) ∂haarAddCircle (T := 2 * Real.pi),
          (B f : AddCircle (2 * Real.pi) → ℂ) θ =
            m θ * (f : AddCircle (2 * Real.pi) → ℂ) θ := by
        simpa [B, fourierCLM] using hAm (fourierCLM f)
      filter_upwards [h1, mulOp_coeFn m hm_meas C hC f] with θ hA hM
      exact hA.trans hM.symm
    have hBcomm : B.comp (shiftMulOp s) = (shiftMulOp s).comp B := by
      rw [hB_eq]
      exact mulOp_comm m (shiftSymbol s) hm_meas (measurable_shiftSymbol s) C 1 hC
        (fun θ => (norm_shiftSymbol s θ).le)
    ext v : 1
    have := congrArg (fun L => L (fourierCLM.symm v)) hBcomm
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at this
    have := congrArg fourierCLM this
    simpa [fracTransOp, ContinuousLinearMap.comp_apply] using this

/-! #### Section 5: Componentwise operations for fractional `s ∉ ℤ` -/

private lemma additive_bdd_near_zero_linear (g : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, g (x + y) = g x + g y)
    (hbdd : ∃ δ M : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → |g x| ≤ M) :
    ∀ x : ℝ, g x = g 1 * x := by
  let gHom : ℝ →+ ℝ := AddMonoidHom.mk' g hadd
  have hg_sub : ∀ x y, g (x - y) = g x - g y := gHom.map_sub
  have hg_zmul : ∀ (n : ℤ) (x : ℝ), g ((n : ℝ) * x) = (n : ℝ) * g x := by
    intro n x
    simpa [gHom, zsmul_eq_mul] using gHom.map_zsmul n x
  have hg_qmul : ∀ (q : ℚ) (x : ℝ), g ((q : ℝ) * x) = (q : ℝ) * g x := by
    intro q x
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : g (((q.den : ℤ) : ℝ) * ((q : ℝ) * x)) = ((q.den : ℤ) : ℝ) * g ((q : ℝ) * x) :=
      hg_zmul (q.den : ℤ) ((q : ℝ) * x)
    have h2 : (((q.den : ℤ) : ℝ) * ((q : ℝ) * x)) = ((q.num : ℝ) * x) := by
      push_cast; rw [Rat.cast_def]; field_simp [hden]
    rw [h2, hg_zmul q.num x] at h1
    push_cast at h1
    have h3 : g ((q : ℝ) * x) = ((q.num : ℝ) / (q.den : ℝ)) * g x := by
      field_simp [hden]; linarith
    rwa [← Rat.cast_def] at h3
  rcases hbdd with ⟨δ, M, hδ, hM⟩
  let h : ℝ → ℝ := fun x => g x - g 1 * x
  have hh_sub : ∀ x y, h (x - y) = h x - h y := by
    intro x y; dsimp [h]; rw [hg_sub]; ring
  have hh_nat : ∀ (n : ℕ) (x : ℝ), h ((n : ℝ) * x) = (n : ℝ) * h x := by
    intro n x; dsimp [h]
    have := hg_zmul (n : ℤ) x
    push_cast at this; rw [this]; ring
  have hh_rat : ∀ q : ℚ, h (q : ℝ) = 0 := by
    intro q; dsimp [h]
    have := hg_qmul q 1
    rw [mul_one] at this; rw [this]; ring
  have hh_bdd : ∀ x : ℝ, |x| < δ → |h x| ≤ M + |g 1| * δ := by
    intro x hx; dsimp [h]
    calc
      |g x - g 1 * x| ≤ |g x| + |g 1 * x| := abs_sub _ _
      _ = |g x| + |g 1| * |x| := by rw [abs_mul]
      _ ≤ M + |g 1| * δ := add_le_add (hM x hx)
            (mul_le_mul_of_nonneg_left hx.le (abs_nonneg _))
  intro x
  have hhx : h x = 0 := by
    by_contra hne
    have hpos : 0 < |h x| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((M + |g 1| * δ) / |h x|)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hnn : 0 ≤ M + |g 1| * δ := le_trans (abs_nonneg _) (hh_bdd 0 (by simpa using hδ))
      exact lt_of_le_of_lt (div_nonneg hnn hpos.le) hn
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (n : ℝ) * x - δ < (n : ℝ) * x + δ by linarith)
    have hdist : |(n : ℝ) * x - (q : ℝ)| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hle1 : (n : ℝ) * |h x| ≤ M + |g 1| * δ := by
      have : |(n : ℝ) * h x| = |h ((n : ℝ) * x - (q : ℝ))| := by
        rw [hh_sub, hh_nat, hh_rat, sub_zero]
      rw [abs_mul, abs_of_pos hn_pos] at this
      rw [this]
      exact hh_bdd _ hdist
    have hgt : M + |g 1| * δ < (n : ℝ) * |h x| := (div_lt_iff₀ hpos).mp hn
    linarith
  dsimp [h] at hhx
  linarith

private lemma commutesComponentwise_iff {s : ℝ} (hs : ∀ m : ℤ, s ≠ (m : ℝ))
    {T : l2C →L[ℂ] l2C} (hT : IsFractionalTranslation s T) (g : ℝ → ℝ) :
    CommutesComponentwise T g ↔ ∃ c : ℝ, ∀ x : ℝ, g x = c * x := by
  have hreal := isFractionalTranslation_preservesRealSignals hT
  constructor
  · rintro ⟨hmem, hcomm⟩
    have hg0 : g 0 = 0 := by
      have h0mem := hmem 0
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at h0mem
      have hto0 := h0mem.tendsto_cofinite_zero
      have heq0 : ‖g 0‖ ^ (2 : ℝ) = 0 := by
        have h1 : Filter.Tendsto (fun _ : ℤ => ‖g 0‖ ^ (2 : ℝ)) Filter.cofinite (nhds 0) := by
          simpa using hto0
        exact tendsto_nhds_unique tendsto_const_nhds h1
      have : ‖g 0‖ = 0 :=
        (Real.rpow_eq_zero (norm_nonneg (g 0)) (by norm_num : (2 : ℝ) ≠ 0)).mp heq0
      exact norm_eq_zero.mp this
    let α : ℝ := sincFilter s
    let β : ℝ := sincFilter (s - 1)
    have hα : α ≠ 0 := sincFilter_ne_zero_of_not_int s hs
    have hβ : β ≠ 0 :=
      sincFilter_ne_zero_of_not_int (s - 1) (fun m hm => hs (m + 1) (by push_cast; linarith))
    have hT_single0 : ∀ z : ℂ, T (lp.single 2 (0 : ℤ) z : l2C) 0 = z * (α : ℂ) := by
      intro z
      rw [hT _ 0]
      have : ∀ j : ℤ, (lp.single 2 (0 : ℤ) z : l2C) j *
          (sincFilter ((0 : ℤ) + s - (j : ℝ)) : ℂ) = if j = 0 then z * (α : ℂ) else 0 := by
        intro j; simp only [lp.single_apply, Pi.single_apply]
        split_ifs with hj
        · subst hj; simp [α]
        · simp
      simp only [this, tsum_ite_eq]
    have hT_single1 : ∀ z : ℂ, T (lp.single 2 (1 : ℤ) z : l2C) 0 = z * (β : ℂ) := by
      intro z
      rw [hT _ 0]
      have : ∀ j : ℤ, (lp.single 2 (1 : ℤ) z : l2C) j *
          (sincFilter ((0 : ℤ) + s - (j : ℝ)) : ℂ) = if j = 1 then z * (β : ℂ) else 0 := by
        intro j; simp only [lp.single_apply, Pi.single_apply]
        split_ifs with hj
        · subst hj; simp [β]
        · simp
      simp only [this, tsum_ite_eq]
    have hsingle0 : ∀ x : ℝ, g (x * α) = g x * α := by
      intro x
      let v : l2C := lp.single 2 (0 : ℤ) (x : ℂ)
      let gv : l2C := lp.single 2 (0 : ℤ) (g x : ℂ)
      have hvR : RealSignal v := by
        intro j; simp only [v, lp.single_apply, Pi.single_apply]; split_ifs <;> simp
      have hgv : ∀ j : ℤ, gv j = (g (v j).re : ℂ) := by
        intro j; simp only [v, gv, lp.single_apply, Pi.single_apply]; split_ifs <;> simp [hg0]
      have h := hcomm v gv hvR hgv 0
      rw [hT_single0 (x : ℂ), hT_single0 (g x : ℂ)] at h
      exact Complex.ofReal_injective (by simpa using h)
    have hsingle1 : ∀ y : ℝ, g (y * β) = g y * β := by
      intro y
      let v : l2C := lp.single 2 (1 : ℤ) (y : ℂ)
      let gv : l2C := lp.single 2 (1 : ℤ) (g y : ℂ)
      have hvR : RealSignal v := by
        intro j; simp only [v, lp.single_apply, Pi.single_apply]; split_ifs <;> simp
      have hgv : ∀ j : ℤ, gv j = (g (v j).re : ℂ) := by
        intro j; simp only [v, gv, lp.single_apply, Pi.single_apply]; split_ifs <;> simp [hg0]
      have h := hcomm v gv hvR hgv 0
      rw [hT_single1 (y : ℂ), hT_single1 (g y : ℂ)] at h
      exact Complex.ofReal_injective (by simpa using h)
    have hpair : ∀ x y : ℝ, g (x * α + y * β) = g x * α + g y * β := by
      intro x y
      let v : l2C := lp.single 2 (0 : ℤ) (x : ℂ) + lp.single 2 (1 : ℤ) (y : ℂ)
      let gv : l2C := lp.single 2 (0 : ℤ) (g x : ℂ) + lp.single 2 (1 : ℤ) (g y : ℂ)
      have hvR : RealSignal v := by
        intro j
        simp only [v, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, Complex.add_im]
        split_ifs <;> simp
      have hgv : ∀ j : ℤ, gv j = (g (v j).re : ℂ) := by
        intro j
        simp only [v, gv, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
          Complex.add_re]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hj1 : j = 1
          · subst hj1; simp
          · simp [hj0, hj1, hg0]
      have hTv0 : T v 0 = ((x * α + y * β : ℝ) : ℂ) := by
        simp only [v, map_add, lp.coeFn_add, Pi.add_apply, hT_single0, hT_single1]
        push_cast; rfl
      have hTgv0 : T gv 0 = ((g x * α + g y * β : ℝ) : ℂ) := by
        simp only [gv, map_add, lp.coeFn_add, Pi.add_apply, hT_single0, hT_single1]
        push_cast; rfl
      have h := hcomm v gv hvR hgv 0
      rw [hTv0, hTgv0] at h
      exact Complex.ofReal_injective (by simpa using h)
    have hadd : ∀ u v : ℝ, g (u + v) = g u + g v := by
      intro u v
      have h := hpair (u / α) (v / β)
      rw [div_mul_cancel₀ u hα, div_mul_cancel₀ v hβ, ← hsingle0 (u / α), ← hsingle1 (v / β),
        div_mul_cancel₀ u hα, div_mul_cancel₀ v hβ] at h
      exact h
    have hbdd : ∃ δ M : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → |g x| ≤ M := by
      by_contra hnot
      push Not at hnot
      have hex : ∀ n : ℕ, ∃ x : ℝ, |x| < 1 / ((n : ℝ) + 1) ∧ 1 < |g x| :=
        fun n => hnot (1 / ((n : ℝ) + 1)) 1 (by positivity)
      choose x hx_small hx_big using hex
      let w_fn : ℤ → ℝ := fun i => if 0 ≤ i then x i.toNat else 0
      have hinj : Function.Injective (Int.ofNat : ℕ → ℤ) := fun _ _ h => Int.ofNat.inj h
      have hw_mem : Memℓp w_fn 2 := by
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
        have hnat : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ℝ)) := by
          have hdom : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (2 : ℕ)) := by
            have := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
            simpa [one_div] using (summable_nat_add_iff 1).mpr this
          refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
          rw [Real.rpow_two]
          exact pow_le_pow_left₀ (norm_nonneg _) (hx_small n).le 2
        rcases hnat with ⟨S, hS⟩
        have hInt : HasSum (fun i : ℤ => ‖w_fn i‖ ^ (2 : ℝ)) S := by
          have hbij := (hinj.hasSum_iff (f := fun i : ℤ => ‖w_fn i‖ ^ (2 : ℝ))
            (a := S) (by
              intro i hi
              have hneg : ¬ 0 ≤ i := fun h0 => hi ⟨i.toNat, Int.toNat_of_nonneg h0⟩
              simp [w_fn, hneg])).mp
          have hS' : HasSum ((fun i : ℤ => ‖w_fn i‖ ^ (2 : ℝ)) ∘ Int.ofNat) S := by
            have heq : ((fun i : ℤ => ‖w_fn i‖ ^ (2 : ℝ)) ∘ Int.ofNat) =
                fun n : ℕ => ‖x n‖ ^ (2 : ℝ) := by
              funext n; simp [w_fn]
            rwa [heq]
          exact hbij hS'
        exact ⟨S, by simpa using hInt⟩
      let w : lp (fun _ : ℤ => ℝ) 2 := ⟨w_fn, hw_mem⟩
      have hgw_mem := hmem w
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hgw_mem
      have hnat_gw : Summable (fun n : ℕ => ‖g (x n)‖ ^ (2 : ℝ)) := by
        have hcomp := hgw_mem.comp_injective hinj
        have heq : ((fun i : ℤ => ‖g (w i)‖ ^ (2 : ENNReal).toReal) ∘ Int.ofNat) =
            fun n : ℕ => ‖g (x n)‖ ^ (2 : ℝ) := by
          funext n; simp [w, w_fn]
        rwa [heq] at hcomp
      have hto0 := hnat_gw.tendsto_atTop_zero
      have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖g (x n)‖ ^ (2 : ℝ) := by
        intro n
        rw [Real.rpow_two, Real.norm_eq_abs]
        nlinarith [hx_big n]
      have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hto0 hge1
      linarith
    exact ⟨g 1, additive_bdd_near_zero_linear g hadd hbdd⟩
  · rintro ⟨c, hc⟩
    refine ⟨?_, ?_⟩
    · intro v
      have h : (fun i : ℤ => g (v i)) = (c • v : lp (fun _ : ℤ => ℝ) 2) := by
        funext i; simp [hc]
      rw [h]
      exact (c • v).2
    · intro v gv hv hgv i
      have hgv_eq : gv = (c : ℂ) • v := by
        apply lp.ext
        funext j
        rw [hgv j, hc, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        have hvj : v j = ((v j).re : ℂ) := Complex.ext rfl (by simp [hv j])
        rw [hvj]; push_cast; rfl
      rw [hgv_eq, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hc]
      have hTvi : T v i = ((T v i).re : ℂ) := Complex.ext rfl (by simp [hreal v hv i])
      rw [hTvi]; push_cast; rfl

/-! #### Assembly of `MainProp` -/

end

end MO398524Proof

theorem OMA.solution : type_of% @OMA.S_mo_398524.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨MO398524Proof.fracTransOp s,
      ⟨MO398524Proof.fracTransOp_isFractionalTranslation s,
        MO398524Proof.isFractionalTranslation_preservesRealSignals
          (MO398524Proof.fracTransOp_isFractionalTranslation s),
        fun m hm v i =>
          MO398524Proof.isFractionalTranslation_int
            (MO398524Proof.fracTransOp_isFractionalTranslation s) m hm v i⟩,
      fun T' hT' => MO398524Proof.isFractionalTranslation_unique hT'.1
        (MO398524Proof.fracTransOp_isFractionalTranslation s)⟩
  · intro s hs T hT A
    exact MO398524Proof.commute_iff_isFiberMultiplier hs hT A
  · intro s hs0 hs1 T hT A
    have hs : s ≠ 0 := abs_pos.mp hs0
    rw [MO398524Proof.commute_iff_isFiberMultiplier hs hT A]
    exact MO398524Proof.isFiberMultiplier_iff_isFourierMultiplier_of_le_one hs0 hs1 A
  · intro s hs1 T hT
    exact MO398524Proof.exists_nonFourier_real_commuting hs1 hT
  · intro A
    exact MO398524Proof.simultaneous_commutant_iff A
  · intro s hs T hT g
    exact MO398524Proof.commutesComponentwise_iff hs hT g
