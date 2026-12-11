import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2


open MeasureTheory Real Filter Topology Set FourierTransform
open scoped Real Complex ENNReal NNReal BigOperators

namespace SpectralR2Core

/-! ### 1. Exact Plancherel on `EuclideanSpace ℝ (Fin d)` and `Fin d → ℝ` -/

section
open scoped ComplexInnerProductSpace

private abbrev ESpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma fourierInv_ae_eq_L2 {d : ℕ} {h : ESpace d → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∀ᵐ x : ESpace d ∂volume, (𝓕⁻ (hh2.toLp h) : Lp ℂ 2 volume) x = 𝓕⁻ h x := by
  let gL2 : Lp ℂ 2 volume := 𝓕⁻ (hh2.toLp h)
  have hgL2_loc : LocallyIntegrable (fun x : ESpace d => (gL2 : ESpace d → ℂ) x) volume :=
    (Lp.memLp gL2).locallyIntegrable one_le_two
  have hg_cont : Continuous (𝓕⁻ h) := by
    have h1 : 𝓕⁻ h = fun x => 𝓕 h (-x) := by
      ext x; exact Real.fourierInv_eq_fourier_neg h x
    rw [h1]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hh1).comp continuous_neg
  have hg_loc : LocallyIntegrable (𝓕⁻ h) volume := hg_cont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hgL2_loc hg_loc fun φ hφ_diff hφ_supp => ?_
  let φC : ESpace d → ℂ := fun x => (φ x : ℂ)
  have hφC_diff : ContDiff ℝ (⊤ : ℕ∞) φC := Complex.ofRealCLM.contDiff.comp hφ_diff
  have hφC_supp : HasCompactSupport φC := hφ_supp.comp_left Complex.ofReal_zero
  let φS : SchwartzMap (ESpace d) ℂ := hφC_supp.toSchwartzMap hφC_diff
  have hφS_apply : ∀ x, φS x = (φ x : ℂ) := fun _ => rfl
  have hLHS : ∫ x : ESpace d, φ x • (gL2 : ESpace d → ℂ) x = ⟪φS.toLp 2 volume, gL2⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φS.coeFn_toLp 2 volume] with x hx
    rw [hx, hφS_apply x, RCLike.inner_apply, Complex.conj_ofReal,
      Complex.real_smul, mul_comm]
  have hinner : ⟪φS.toLp 2 volume, gL2⟫ = ⟪(𝓕 φS).toLp 2 volume, hh2.toLp h⟫ := by
    rw [← Lp.inner_fourier_eq (φS.toLp 2 volume) gL2]
    have h1 : 𝓕 gL2 = hh2.toLp h := FourierInvPair.fourier_fourierInv_eq (hh2.toLp h)
    rw [h1, SchwartzMap.toLp_fourier_eq]
  have hRHS1 : ⟪(𝓕 φS).toLp 2 volume, hh2.toLp h⟫ = ∫ ξ : ESpace d, star (𝓕 (φS : ESpace d → ℂ) ξ) * h ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 φS).coeFn_toLp 2 volume, hh2.coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ1, hξ2, RCLike.inner_apply, SchwartzMap.fourier_coe, Complex.star_def, mul_comm]
  have hstar_fourier : ∀ ξ : ESpace d, star (𝓕 (φS : ESpace d → ℂ) ξ) = 𝓕⁻ (φS : ESpace d → ℂ) ξ := by
    intro ξ
    rw [Real.fourier_eq, Real.fourierInv_eq]
    have hconj : star (∫ x : ESpace d, 𝐞 (-inner ℝ x ξ) • φS x) =
        ∫ x : ESpace d, star (𝐞 (-inner ℝ x ξ) • φS x) := by
      simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
        (φ := fun x : ESpace d => 𝐞 (-inner ℝ x ξ) • φS x)).symm
    rw [hconj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hφS_apply x, Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, Real.fourierChar_apply]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    congr 2; push_cast; ring
  have hfub : ∫ ξ : ESpace d, (𝓕⁻ (φS : ESpace d → ℂ) ξ) * h ξ = ∫ x : ESpace d, φ x • 𝓕⁻ h x := by
    simp_rw [Real.fourierInv_eq]
    have hprod_int : Integrable (Function.uncurry fun (ξ x : ESpace d) =>
        (𝐞 (inner ℝ ξ x) • φS x) * h ξ) (volume.prod volume) := by
      have hdom : Integrable (Function.uncurry fun (ξ x : ESpace d) => ‖h ξ‖ * ‖φS x‖) (volume.prod volume) :=
        hh1.norm.mul_prod φS.integrable.norm
      refine hdom.mono' ?_ (Eventually.of_forall fun ⟨ξ, x⟩ => ?_)
      · exact (((Real.continuous_fourierChar.comp (continuous_inner (𝕜 := ℝ))).smul
          (φS.continuous.comp continuous_snd)).aestronglyMeasurable).mul
          (hh1.aestronglyMeasurable.comp_fst)
      · dsimp only [Function.uncurry]
        rw [norm_mul, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, mul_comm]
    have h1 : ∫ ξ : ESpace d, (∫ v : ESpace d, 𝐞 (inner ℝ v ξ) • φS v) * h ξ =
        ∫ ξ : ESpace d, ∫ x : ESpace d, (𝐞 (inner ℝ ξ x) • φS x) * h ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← MeasureTheory.integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [real_inner_comm x ξ]
    have h2 : ∫ x : ESpace d, φ x • (∫ v : ESpace d, 𝐞 (inner ℝ v x) • h v) =
        ∫ x : ESpace d, ∫ ξ : ESpace d, (𝐞 (inner ℝ ξ x) • φS x) * h ξ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.real_smul, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hφS_apply x, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
    rw [h1, h2, MeasureTheory.integral_integral_swap hprod_int]
  rw [hLHS, hinner, hRHS1]
  simp_rw [hstar_fourier]
  exact hfub

private lemma plancherel_fourierInv_L1_L2 {d : ℕ} {h : ESpace d → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∫⁻ x : ESpace d, ENNReal.ofReal (‖𝓕⁻ h x‖ ^ 2) = ∫⁻ ξ : ESpace d, ENNReal.ofReal (‖h ξ‖ ^ 2) := by
  let gL2 : Lp ℂ 2 volume := 𝓕⁻ (hh2.toLp h)
  have hae : (gL2 : ESpace d → ℂ) =ᵐ[volume] 𝓕⁻ h := fourierInv_ae_eq_L2 hh1 hh2
  have hnorm_eq : eLpNorm (gL2 : ESpace d → ℂ) 2 volume = eLpNorm (hh2.toLp h : ESpace d → ℂ) 2 volume := by
    have h1 : ‖gL2‖ = ‖hh2.toLp h‖ := by
      have h2 := Lp.norm_fourier_eq gL2
      rw [FourierInvPair.fourier_fourierInv_eq (hh2.toLp h)] at h2
      exact h2.symm
    have h2 : ENNReal.ofReal ‖gL2‖ = ENNReal.ofReal ‖hh2.toLp h‖ := congrArg ENNReal.ofReal h1
    rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top gL2),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (hh2.toLp h))] at h2
    exact h2
  have h1 : eLpNorm (𝓕⁻ h) 2 volume = eLpNorm h 2 volume := by
    rw [← eLpNorm_congr_ae hae, hnorm_eq, eLpNorm_congr_ae hh2.coeFn_toLp]
  have hsq : ∀ (F : ESpace d → ℂ), (eLpNorm F 2 volume) ^ (2 : ℝ) = ∫⁻ x : ESpace d, ENNReal.ofReal (‖F x‖ ^ 2) := by
    intro F
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two]
  rw [← hsq (𝓕⁻ h), ← hsq h, h1]

private lemma plancherel_fourier_L1_L2 {d : ℕ} {h : ESpace d → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∫⁻ ξ : ESpace d, ENNReal.ofReal (‖𝓕 h ξ‖ ^ 2) = ∫⁻ x : ESpace d, ENNReal.ofReal (‖h x‖ ^ 2) := by
  have hneg : ∀ ξ : ESpace d, 𝓕 h ξ = 𝓕⁻ h (-ξ) := fun ξ => by
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  simp_rw [hneg]
  have hmp : MeasurePreserving (fun ξ : ESpace d => -ξ) volume volume := Measure.measurePreserving_neg volume
  have heq : ∫⁻ ξ : ESpace d, ENNReal.ofReal (‖𝓕⁻ h (-ξ)‖ ^ 2) =
      ∫⁻ ξ : ESpace d, ENNReal.ofReal (‖𝓕⁻ h ξ‖ ^ 2) :=
    hmp.lintegral_comp_emb (MeasurableEquiv.neg (ESpace d)).measurableEmbedding
      (fun ξ => ENNReal.ofReal (‖𝓕⁻ h ξ‖ ^ 2))
  rw [heq]
  exact plancherel_fourierInv_L1_L2 hh1 hh2

end

lemma expChar_eq_fourierChar {d : ℕ} (ξ x : Fin d → ℝ) :
    exponentialCharacter (-ξ) x =
      (𝐞 (-inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))) : ℂ) := by
  unfold exponentialCharacter
  rw [Real.fourierChar_apply]
  have hinner : inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) = ∑ i : Fin d, ξ i * x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [hinner]
  congr 1
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

lemma plancherel_pi {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal (‖∫ x : Fin d → ℝ, exponentialCharacter (-ξ) x * h x‖ ^ 2) =
      ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (‖h x‖ ^ 2) := by
  let hE : EuclideanSpace ℝ (Fin d) → ℂ := fun x => h (WithLp.ofLp x)
  have hmp_of : MeasurePreserving (@WithLp.ofLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hmp_to : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hemb_of : MeasurableEmbedding (@WithLp.ofLp 2 (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have hemb_to : MeasurableEmbedding (@WithLp.toLp 2 (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hhE1 : Integrable hE volume := hmp_of.integrable_comp_emb hemb_of |>.mpr hh1
  have hhE2 : MemLp hE 2 volume := hh2.comp_measurePreserving hmp_of
  have hF_eq : ∀ ξ : Fin d → ℝ,
      ∫ x : Fin d → ℝ, exponentialCharacter (-ξ) x * h x =
        𝓕 hE (WithLp.toLp 2 ξ) := fun ξ => by
    rw [Real.fourier_eq]
    have h1 := hmp_of.integral_comp hemb_of (fun x : Fin d → ℝ => exponentialCharacter (-ξ) x * h x)
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [hE]
    rw [Circle.smul_def, smul_eq_mul, expChar_eq_fourierChar]
  simp_rw [hF_eq]
  have hLHS : ∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal (‖𝓕 hE (WithLp.toLp 2 ξ)‖ ^ 2) =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖𝓕 hE ξ‖ ^ 2) :=
    hmp_to.lintegral_comp_emb hemb_to (fun ξ => ENNReal.ofReal (‖𝓕 hE ξ‖ ^ 2))
  have hRHS : ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖hE x‖ ^ 2) =
      ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (‖h x‖ ^ 2) :=
    hmp_of.lintegral_comp_emb hemb_of (fun x => ENNReal.ofReal (‖h x‖ ^ 2))
  rw [hLHS, plancherel_fourier_L1_L2 hhE1 hhE2, hRHS]

/-! ### 2. Basic Properties of `exponentialCharacter` and `hatSet` -/

lemma expChar_zero {d : ℕ} (x : Fin d → ℝ) : exponentialCharacter 0 x = 1 := by
  simp [exponentialCharacter]

lemma expChar_add {d : ℕ} (u v x : Fin d → ℝ) :
    exponentialCharacter (u + v) x = exponentialCharacter u x * exponentialCharacter v x := by
  unfold exponentialCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast
  ring

lemma expChar_sub {d : ℕ} (u v x : Fin d → ℝ) :
    exponentialCharacter (v - u) x = star (exponentialCharacter u x) * exponentialCharacter v x := by
  have hstar : star (exponentialCharacter u x) = exponentialCharacter (-u) x := by
    unfold exponentialCharacter
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    congr 1
    push_cast
    ring
  rw [hstar, ← expChar_add, neg_add_eq_sub]

noncomputable def hatSet {d : ℕ} (Ω : Set (Fin d → ℝ)) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x in Ω, exponentialCharacter (-ξ) x

lemma continuous_hatSet {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_fin : volume Ω ≠ ⊤) :
    Continuous (hatSet Ω) := by
  unfold hatSet
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : Fin d → ℝ => (1 : ℝ)) ?_ ?_
    (integrableOn_const hΩ_fin) ?_
  · intro ξ
    exact (continuous_exponentialCharacter (-ξ)).aestronglyMeasurable
  · intro ξ
    exact Eventually.of_forall fun x => by rw [norm_exponentialCharacter]
  · refine Eventually.of_forall fun x => ?_
    unfold exponentialCharacter
    have hsum : Continuous (fun ξ : Fin d → ℝ => ∑ i : Fin d, (-ξ) i * x i) :=
      continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).neg).mul continuous_const
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hsum))

lemma hatSet_zero {d : ℕ} (Ω : Set (Fin d → ℝ)) :
    hatSet Ω 0 = (volume.real Ω : ℂ) := by
  unfold hatSet
  simp only [neg_zero, expChar_zero, integral_const, Measure.restrict_apply_univ, Measure.real]
  simp [Complex.real_smul]

lemma hatSet_neg {d : ℕ} (Ω : Set (Fin d → ℝ)) (ξ : Fin d → ℝ) :
    hatSet Ω (-ξ) = star (hatSet Ω ξ) := by
  unfold hatSet
  have hconj : star (∫ x in Ω, exponentialCharacter (-ξ) x) =
      ∫ x in Ω, star (exponentialCharacter (-ξ) x) := by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
      (μ := volume.restrict Ω) (φ := fun x : Fin d → ℝ => exponentialCharacter (-ξ) x)).symm
  rw [hconj, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h := expChar_sub (-ξ) 0 x
  simp only [zero_sub, neg_neg, expChar_zero, mul_one] at h
  exact h

lemma norm_hatSet_neg {d : ℕ} (Ω : Set (Fin d → ℝ)) (ξ : Fin d → ℝ) :
    ‖hatSet Ω (-ξ)‖ = ‖hatSet Ω ξ‖ := by
  rw [hatSet_neg, norm_star]

lemma plancherel_hatSet {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩm : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) :
    ∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal (‖hatSet Ω ξ‖ ^ 2) = volume Ω := by
  let h : (Fin d → ℝ) → ℂ := Ω.indicator (fun _ => (1 : ℂ))
  have hh1 : Integrable h volume := (integrable_indicator_iff hΩm).mpr (integrableOn_const hΩ_fin)
  have hh2 : MemLp h 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hh1.aestronglyMeasurable]
    have h1 : Integrable (Ω.indicator (fun _ => (1 : ℝ))) volume :=
      (integrable_indicator_iff hΩm).mpr (integrableOn_const hΩ_fin)
    refine h1.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [h, hx]
  have hF : ∀ ξ : Fin d → ℝ, ∫ x : Fin d → ℝ, exponentialCharacter (-ξ) x * h x = hatSet Ω ξ := fun ξ => by
    unfold hatSet
    rw [← integral_indicator hΩm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [h, hx]
  have hpl := plancherel_pi hh1 hh2
  simp_rw [hF] at hpl
  rw [hpl]
  have hpt : (fun x : Fin d → ℝ => ENNReal.ofReal (‖h x‖ ^ 2)) = Ω.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) := by
    ext x; by_cases hx : x ∈ Ω <;> simp [h, hx]
  rw [hpt, lintegral_indicator_one hΩm]

lemma integrable_norm_sq_hatSet {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩm : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) :
    Integrable (fun ξ : Fin d → ℝ => ‖hatSet Ω ξ‖ ^ 2) volume := by
  refine ⟨((continuous_hatSet hΩ_fin).norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  rw [plancherel_hatSet hΩm hΩ_fin]
  exact hΩ_fin.lt_top

lemma hatSet_tail_small {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩm : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧
      ∫⁻ y in {y : Fin d → ℝ | L ≤ ‖y‖}, ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) ≤ ENNReal.ofReal η := by
  have hint := integrable_norm_sq_hatSet hΩm hΩ_fin
  let g : ℕ → (Fin d → ℝ) → ℝ := fun N y =>
    ({y : Fin d → ℝ | (N : ℝ) ≤ ‖y‖}).indicator (fun y => ‖hatSet Ω y‖ ^ 2) y
  have hmeas_set : ∀ N : ℕ, MeasurableSet {y : Fin d → ℝ | (N : ℝ) ≤ ‖y‖} := fun N =>
    isClosed_le continuous_const continuous_norm |>.measurableSet
  have htend : Tendsto (fun N : ℕ => ∫ y : Fin d → ℝ, g N y) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Fin d → ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖hatSet Ω y‖ ^ 2) ?_ hint ?_ ?_
    · intro N
      exact ((continuous_hatSet hΩ_fin).norm.pow 2).aestronglyMeasurable.indicator (hmeas_set N)
    · intro N
      refine Eventually.of_forall fun y => ?_
      dsimp only [g]
      by_cases hy : (N : ℝ) ≤ ‖y‖
      · simp [hy, Real.norm_of_nonneg (sq_nonneg _)]
      · simp [hy]
    · refine Eventually.of_forall fun y => ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖y‖
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      dsimp only [g]
      have hnot : ¬ ((N : ℝ) ≤ ‖y‖) := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      simp [hnot]
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend η hη
  let M : ℕ := max N 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M from lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  have hM_le : ∫ y : Fin d → ℝ, g M y ≤ η := by
    have hdist := hN M (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hdist
    · exact hdist.le
    · exact integral_nonneg fun y => by
        dsimp only [g]; by_cases hy : (M : ℝ) ≤ ‖y‖ <;> simp [hy]
  refine ⟨(M : ℝ), hM_pos, ?_⟩
  have hInt_M : Integrable (g M) volume :=
    hint.indicator (hmeas_set M)
  have hEq : ∫⁻ y in {y : Fin d → ℝ | (M : ℝ) ≤ ‖y‖}, ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) =
      ENNReal.ofReal (∫ y : Fin d → ℝ, g M y) := by
    rw [← lintegral_indicator (hmeas_set M)]
    have hpt : ({y : Fin d → ℝ | (M : ℝ) ≤ ‖y‖}).indicator (fun y => ENNReal.ofReal (‖hatSet Ω y‖ ^ 2)) =
        fun y => ENNReal.ofReal (g M y) := by
      ext y; dsimp only [g]; by_cases hy : (M : ℝ) ≤ ‖y‖ <;> simp [hy]
    rw [hpt, ofReal_integral_eq_lintegral_ofReal hInt_M
      (Eventually.of_forall fun y => by dsimp only [g]; by_cases hy : (M : ℝ) ≤ ‖y‖ <;> simp [hy])]
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal hM_le

/-! ### 3. Inner Products of Exponentials and Parseval Identity -/

section
open scoped ComplexInnerProductSpace

lemma inner_expChar_eq_hatSet {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_fin : volume Ω ≠ ⊤)
    (u v : Fin d → ℝ) :
    ⟪(exponentialCharacter_memLp hΩ_fin u).toLp (exponentialCharacter u),
     (exponentialCharacter_memLp hΩ_fin v).toLp (exponentialCharacter v)⟫ =
      hatSet Ω (u - v) := by
  rw [L2.inner_def]
  unfold hatSet
  refine integral_congr_ae ?_
  filter_upwards [(exponentialCharacter_memLp hΩ_fin u).coeFn_toLp,
    (exponentialCharacter_memLp hΩ_fin v).coeFn_toLp] with x hu hv
  rw [hu, hv, RCLike.inner_apply]
  have h1 := expChar_sub u v x
  rw [Complex.star_def] at h1
  rw [mul_comm, ← h1, neg_sub]

lemma norm_expChar_toLp {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ_fin : volume Ω ≠ ⊤)
    (u : Fin d → ℝ) :
    ‖(exponentialCharacter_memLp hΩ_fin u).toLp (exponentialCharacter u)‖ =
      Real.sqrt (volume.real Ω) := by
  have hsq : ‖(exponentialCharacter_memLp hΩ_fin u).toLp (exponentialCharacter u)‖ ^ 2 =
      volume.real Ω := by
    have h1 := inner_self_eq_norm_sq (𝕜 := ℂ)
      ((exponentialCharacter_memLp hΩ_fin u).toLp (exponentialCharacter u))
    rw [inner_expChar_eq_hatSet hΩ_fin u u, sub_self, hatSet_zero] at h1
    exact_mod_cast h1.symm
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

lemma parseval_of_spectralPair {d : ℕ} {Ω Λ : Set (Fin d → ℝ)}
    (hsp : spectralPair Ω Λ) (x : Fin d → ℝ) :
    ∑' u : Λ, ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2) =
      ENNReal.ofReal ((volume.real Ω) ^ 2) := by
  rcases hsp with ⟨_, hΩ_pos, hΩ_fin, hortho, hdense⟩
  let V : ℝ := volume.real Ω
  have hV_pos : 0 < V := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  let e : (Fin d → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
    (exponentialCharacter_memLp hΩ_fin ξ).toLp (exponentialCharacter ξ)
  let c : ℂ := ((Real.sqrt V)⁻¹ : ℝ)
  let bvec : Λ → Lp ℂ 2 (volume.restrict Ω) := fun u => c • e u.1
  have hsqrt_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hb_ortho : Orthonormal ℂ bvec := by
    rw [orthonormal_iff_ite]
    intro u v
    dsimp only [bvec, c]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, inner_expChar_eq_hatSet hΩ_fin u.1 u.1, sub_self, hatSet_zero]
      have hsq : (Real.sqrt V)⁻¹ * ((Real.sqrt V)⁻¹ * V) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hV_pos.le, inv_mul_cancel₀ hV_pos.ne']
      exact_mod_cast hsq
    · rw [if_neg huv, hortho u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h)), mul_zero, mul_zero]
  have hb_dense : ⊤ ≤ (Submodule.span ℂ (Set.range bvec)).topologicalClosure := by
    have hspan_eq : Submodule.span ℂ (Set.range bvec) =
        Submodule.span ℂ (Set.range fun u : Λ => e u.1) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨u, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, rfl⟩
        have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hsqrt_pos.ne')
        have heq : e u.1 = c⁻¹ • bvec u := by
          dsimp only [bvec]; rw [inv_smul_smul₀ hc_ne]
        dsimp only
        rw [heq]
        exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨u, rfl⟩)
    rw [hspan_eq, hdense]
  let B : HilbertBasis Λ ℂ (Lp ℂ 2 (volume.restrict Ω)) := HilbertBasis.mk hb_ortho hb_dense
  have hsumC : HasSum (fun u : Λ => ⟪e x, B u⟫ * ⟪B u, e x⟫) ⟪e x, e x⟫ :=
    B.hasSum_inner_mul_inner (e x) (e x)
  have hterm : ∀ u : Λ, (⟪e x, B u⟫ * ⟪B u, e x⟫).re = V⁻¹ * ‖hatSet Ω (x - u.1)‖ ^ 2 := by
    intro u
    have hBu : B u = bvec u := congrFun (HilbertBasis.coe_mk hb_ortho hb_dense) u
    rw [hBu, ← inner_conj_symm (e x) (bvec u)]
    have hmul : starRingEnd ℂ ⟪bvec u, e x⟫ * ⟪bvec u, e x⟫ = ((‖⟪bvec u, e x⟫‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    rw [hmul, Complex.ofReal_re]
    dsimp only [bvec, c]
    rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow,
      Real.sq_sqrt hV_pos.le, inner_expChar_eq_hatSet hΩ_fin u.1 x]
    have hneg : ‖hatSet Ω (u.1 - x)‖ = ‖hatSet Ω (x - u.1)‖ := by
      rw [← neg_sub x u.1, norm_hatSet_neg]
    rw [hneg]
  have hsumR : HasSum (fun u : Λ => V⁻¹ * ‖hatSet Ω (x - u.1)‖ ^ 2) V := by
    have hre := Complex.reCLM.hasSum hsumC
    have hEx : (⟪e x, e x⟫).re = V := by
      rw [inner_expChar_eq_hatSet hΩ_fin x x, sub_self, hatSet_zero, Complex.ofReal_re]
    simp only [Complex.reCLM_apply] at hre
    rw [hEx] at hre
    exact hre.congr_fun fun u => (hterm u).symm
  have hsumR2 : HasSum (fun u : Λ => ‖hatSet Ω (x - u.1)‖ ^ 2) (V ^ 2) := by
    have hmul := hsumR.mul_left V
    have hV2 : V * V = V ^ 2 := (sq V).symm
    rw [hV2] at hmul
    exact hmul.congr_fun fun u => by rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumR2.summable, hsumR2.tsum_eq]

end

/-! ### 4. Uniform Separation, Packing Bound, Finiteness, and Countability -/

lemma separation_of_ortho {d : ℕ} {Ω Λ : Set (Fin d → ℝ)}
    (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hortho : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → hatSet Ω (v - u) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → δ ≤ ‖u - v‖ := by
  have hcont := continuous_hatSet hΩ_fin
  have h0 : hatSet Ω 0 ≠ 0 := by
    rw [hatSet_zero]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin).ne'
  have hopen : IsOpen {ξ : Fin d → ℝ | hatSet Ω ξ ≠ 0} :=
    isOpen_ne.preimage hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨δ, hδ_pos, fun u hu v hv huv => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : v - u ∈ Metric.ball (0 : Fin d → ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_sub_rev]
    exact hlt
  exact hball hmem (hortho u hu v hv huv)

lemma volume_Icc_pi_eq {d : ℕ} (a b : Fin d → ℝ) :
    volume (Set.Icc a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hpi : Set.Icc a b = Set.pi Set.univ fun i => Set.Icc (a i) (b i) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [hpi, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  simp_rw [Real.volume_Icc]

lemma volume_Icc_pi_real_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume.real (Set.Icc a b) = ∏ i : Fin d, (b i - a i) := by
  rw [Measure.real, volume_Icc_pi_eq, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))

lemma card_box_le_of_sep {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {c : Fin d → ℝ} {S : ℝ} (hS : 0 ≤ S)
    {F : Finset (Fin d → ℝ)}
    (hsep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → δ ≤ ‖u - v‖)
    (hbox : ∀ u ∈ F, ∀ i : Fin d, |u i - c i| ≤ S) :
    (F.card : ℝ) ≤ ((2 * S + δ) / δ) ^ d := by
  let B : (Fin d → ℝ) → Set (Fin d → ℝ) := fun u =>
    Set.pi Set.univ fun i : Fin d => Set.Ioo (u i - δ / 2) (u i + δ / 2)
  have hB_meas : ∀ u : Fin d → ℝ, MeasurableSet (B u) := fun u =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hB_vol : ∀ u : Fin d → ℝ, volume (B u) = ENNReal.ofReal (δ ^ d) := fun u => by
    dsimp only [B]
    rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
    simp_rw [Real.volume_Ioo]
    have hterm : ∀ i : Fin d, ENNReal.ofReal ((u i + δ / 2) - (u i - δ / 2)) = ENNReal.ofReal δ := fun i => by
      congr 1; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hδ.le]
  have hdisj : Set.PairwiseDisjoint (F : Set (Fin d → ℝ)) B := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro y hyu hyv
    have hlt : ‖u - v‖ < δ := by
      rw [pi_norm_lt_iff hδ]
      intro i
      have h1 := hyu i (Set.mem_univ i)
      have h2 := hyv i (Set.mem_univ i)
      simp only [Set.mem_Ioo] at h1 h2
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    exact not_lt_of_ge (hsep u hu v hv huv) hlt
  let Big : Set (Fin d → ℝ) := Set.Icc (fun i => c i - (S + δ / 2)) (fun i => c i + (S + δ / 2))
  have hsub : (⋃ u ∈ F, B u) ⊆ Big := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨u, hu, hyu⟩ := hy
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := (hyu i (Set.mem_univ i)).1
      have h2 := (abs_le.mp (hbox u hu i)).1
      linarith
    · have h1 := (hyu i (Set.mem_univ i)).2
      have h2 := (abs_le.mp (hbox u hu i)).2
      linarith
  have hBig_vol : volume Big = ENNReal.ofReal ((2 * S + δ) ^ d) := by
    dsimp only [Big]
    rw [volume_Icc_pi_eq]
    have hterm : ∀ i : Fin d, ENNReal.ofReal ((c i + (S + δ / 2)) - (c i - (S + δ / 2))) =
        ENNReal.ofReal (2 * S + δ) := fun i => by congr 1; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * S + δ)]
  have hineq : (F.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ d) ≤ ENNReal.ofReal ((2 * S + δ) ^ d) := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ d)
        = ∑ u ∈ F, volume (B u) := by
          simp_rw [hB_vol, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ u ∈ F, B u) :=
          (measure_biUnion_finset hdisj (fun u _ => hB_meas u)).symm
      _ ≤ volume Big := measure_mono hsub
      _ = ENNReal.ofReal ((2 * S + δ) ^ d) := hBig_vol
  have hineqR : (F.card : ℝ) * δ ^ d ≤ (2 * S + δ) ^ d := by
    have h1 : ENNReal.ofReal ((F.card : ℝ) * δ ^ d) ≤ ENNReal.ofReal ((2 * S + δ) ^ d) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact hineq
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) d)).mp h1
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hδ d)).mpr hineqR

lemma finite_inter_box_of_sep {d : ℕ} {Λ : Set (Fin d → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → δ ≤ ‖u - v‖) (c : Fin d → ℝ) {S : ℝ} (hS : 0 ≤ S) :
    (Λ ∩ {u : Fin d → ℝ | ∀ i : Fin d, |u i - c i| ≤ S}).Finite := by
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (((2 * S + δ) / δ) ^ d)
  obtain ⟨F, hFsub, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N
  have hle := card_box_le_of_sep hδ hS
    (fun u hu v hv huv => hsep u (hFsub hu).1 v (hFsub hv).1 huv)
    (fun u hu => (hFsub hu).2)
  rw [hFcard] at hle
  linarith

lemma countable_of_sep {d : ℕ} {Λ : Set (Fin d → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → δ ≤ ‖u - v‖) :
    Λ.Countable := by
  have hcov : Λ ⊆ ⋃ N : ℕ, (Λ ∩ {u : Fin d → ℝ | ∀ i : Fin d, |u i - (0 : Fin d → ℝ) i| ≤ (N : ℝ)}) := by
    intro u hu
    obtain ⟨N, hN⟩ := exists_nat_ge ‖u‖
    refine Set.mem_iUnion.mpr ⟨N, hu, fun i => ?_⟩
    simp only [Pi.zero_apply, sub_zero]
    exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i) hN
  exact (Set.countable_iUnion fun N : ℕ =>
    (finite_inter_box_of_sep hδ hsep 0 (Nat.cast_nonneg N)).countable).mono hcov

/-! ### 5. Elementary Bernoulli Inequality -/

lemma bernoulli_sub_le (d : ℕ) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((d : ℝ) + 1) * x
        ≤ (1 - (d : ℝ) * x) * (1 - x) := by nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg x]
      _ ≤ (1 - x) ^ d * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (d + 1) := by ring

end SpectralR2Core


open MeasureTheory Real Filter Topology Set SpectralR2Core
open scoped Real Complex ENNReal NNReal BigOperators

namespace SpectralR2H1

/-! ### 1. Elementary Bessel Identity and Orthogonality-to-Density Lemma -/

section
open scoped ComplexInnerProductSpace

lemma bessel_sq_norm_eq {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB_pos : 0 < volume B) (hB_fin : volume B ≠ ⊤)
    (D : Finset (Fin d → ℝ))
    (hortho : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → hatSet B (u - v) = 0)
    (x : Fin d → ℝ) :
    let e : (Fin d → ℝ) → Lp ℂ 2 (volume.restrict B) := fun ξ =>
      (exponentialCharacter_memLp hB_fin ξ).toLp (exponentialCharacter ξ)
    let V : ℝ := volume.real B
    ‖e x - ∑ u ∈ D, (((V : ℂ)⁻¹ * ⟪e u, e x⟫) • e u)‖ ^ 2 =
      V - V⁻¹ * ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2 := by
  intro e V
  have hV_pos : 0 < V := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hV_ne : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV_pos.ne'
  let c : (Fin d → ℝ) → ℂ := fun u => (V : ℂ)⁻¹ * ⟪e u, e x⟫
  let p : Lp ℂ 2 (volume.restrict B) := ∑ u ∈ D, c u • e u
  have hex : ⟪e x, e x⟫ = (V : ℂ) := by
    rw [inner_expChar_eq_hatSet hB_fin x x, sub_self, hatSet_zero]
  have hinner_uv : ∀ u ∈ D, ∀ v ∈ D, ⟪e u, e v⟫ = if u = v then (V : ℂ) else 0 := fun u hu v hv => by
    by_cases huv : u = v
    · subst huv; rw [if_pos rfl, inner_expChar_eq_hatSet hB_fin u u, sub_self, hatSet_zero]
    · rw [if_neg huv, inner_expChar_eq_hatSet hB_fin u v, hortho u hu v hv huv]
  have hpp : ⟪p, p⟫ = ∑ u ∈ D, (((V⁻¹ * ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ)) := by
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [inner_sum, Finset.sum_eq_single u]
    · rw [inner_smul_left, inner_smul_right, hinner_uv u hu u hu, if_pos rfl]
      dsimp only [c]
      rw [map_mul, map_inv₀, Complex.conj_ofReal]
      have hconj : starRingEnd ℂ ⟪e u, e x⟫ * ⟪e u, e x⟫ = ((‖⟪e u, e x⟫‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; rfl
      have hnorm : ‖⟪e u, e x⟫‖ = ‖hatSet B (x - u)‖ := by
        rw [inner_expChar_eq_hatSet hB_fin u x, ← neg_sub x u, norm_hatSet_neg]
      calc (V : ℂ)⁻¹ * starRingEnd ℂ ⟪e u, e x⟫ * ((V : ℂ)⁻¹ * ⟪e u, e x⟫ * (V : ℂ))
          = (V : ℂ)⁻¹ * (starRingEnd ℂ ⟪e u, e x⟫ * ⟪e u, e x⟫) * ((V : ℂ)⁻¹ * (V : ℂ)) := by ring
        _ = (V : ℂ)⁻¹ * ((‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ) * 1 := by
            rw [hconj, hnorm, inv_mul_cancel₀ hV_ne]
        _ = ((V⁻¹ * ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    · intro v hv hvu
      rw [inner_smul_left, inner_smul_right, hinner_uv u hu v hv, if_neg hvu.symm, mul_zero, mul_zero]
    · intro hnu; exact absurd hu hnu
  have hexp : ⟪e x, p⟫ = ∑ u ∈ D, (((V⁻¹ * ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ)) := by
    dsimp only [p]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_smul_right]
    dsimp only [c]
    rw [← inner_conj_symm (e x) (e u)]
    have hconj : starRingEnd ℂ ⟪e u, e x⟫ * ⟪e u, e x⟫ = ((‖⟪e u, e x⟫‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    have hnorm : ‖⟪e u, e x⟫‖ = ‖hatSet B (x - u)‖ := by
      rw [inner_expChar_eq_hatSet hB_fin u x, ← neg_sub x u, norm_hatSet_neg]
    calc (V : ℂ)⁻¹ * ⟪e u, e x⟫ * starRingEnd ℂ ⟪e u, e x⟫
        = (V : ℂ)⁻¹ * (starRingEnd ℂ ⟪e u, e x⟫ * ⟪e u, e x⟫) := by ring
      _ = ((V⁻¹ * ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ) := by rw [hconj, hnorm]; push_cast; ring
  have hpex : ⟪p, e x⟫ = ∑ u ∈ D, (((V⁻¹ * ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← inner_conj_symm p (e x), hexp, map_sum]
    refine Finset.sum_congr rfl fun u _ => Complex.conj_ofReal _
  have hnorm_sq : ((‖e x - p‖ ^ 2 : ℝ) : ℂ) = ⟪e x - p, e x - p⟫ := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e x - p)
    push_cast at h1 ⊢
    exact h1.symm
  have hcalc : ⟪e x - p, e x - p⟫ = ((V - V⁻¹ * ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hex, hexp, hpex, hpp]
    have hsum_cast : (∑ u ∈ D, (((V⁻¹ * ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ))) =
        ((V⁻¹ * ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; push_cast; rfl
    rw [hsum_cast]; push_cast; ring
  rw [hcalc] at hnorm_sq
  dsimp only [p, c] at hnorm_sq
  exact_mod_cast hnorm_sq

lemma bessel_finset_of_ortho {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB_pos : 0 < volume B) (hB_fin : volume B ≠ ⊤)
    (D : Finset (Fin d → ℝ))
    (hortho : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → hatSet B (u - v) = 0)
    (x : Fin d → ℝ) :
    ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2 ≤ (volume.real B) ^ 2 := by
  have hV_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hsq := bessel_sq_norm_eq hB_pos hB_fin D hortho x
  have hnn : 0 ≤ volume.real B - (volume.real B)⁻¹ * ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2 := by
    rw [← hsq]; exact sq_nonneg _
  have h1 : (volume.real B)⁻¹ * ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2 ≤ volume.real B := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hV_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul, ← sq] at h2
  exact h2

lemma bessel_tsum_of_ortho {d : ℕ} {B Λ : Set (Fin d → ℝ)}
    (hB_pos : 0 < volume B) (hB_fin : volume B ≠ ⊤)
    (hortho : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → hatSet B (u - v) = 0)
    (x : Fin d → ℝ) :
    Summable (fun u : Λ => ‖hatSet B (x - u.1)‖ ^ 2) ∧
      ∑' u : Λ, ‖hatSet B (x - u.1)‖ ^ 2 ≤ (volume.real B) ^ 2 := by
  have hfin : ∀ F : Finset Λ, ∑ u ∈ F, ‖hatSet B (x - u.1)‖ ^ 2 ≤ (volume.real B) ^ 2 := fun F => by
    let D : Finset (Fin d → ℝ) := F.map ⟨Subtype.val, Subtype.val_injective⟩
    have hD_ortho : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → hatSet B (u - v) = 0 := by
      intro u hu v hv huv
      simp only [D, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
      obtain ⟨u', _, rfl⟩ := hu
      obtain ⟨v', _, rfl⟩ := hv
      exact hortho u'.1 u'.2 v'.1 v'.2 huv
    have hsum_eq : ∑ u ∈ F, ‖hatSet B (x - u.1)‖ ^ 2 = ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2 := by
      simp [D]
    rw [hsum_eq]
    exact bessel_finset_of_ortho hB_pos hB_fin D hD_ortho x
  have hsumm : Summable (fun u : Λ => ‖hatSet B (x - u.1)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hsumm, Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfin⟩

lemma spectralPair_of_ae_parseval {d : ℕ} {B Λ : Set (Fin d → ℝ)}
    (hBm : MeasurableSet B) (hB_pos : 0 < volume B) (hB_fin : volume B ≠ ⊤)
    (hortho : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → hatSet B (u - v) = 0)
    (hae : ∀ᵐ z : Fin d → ℝ ∂volume, ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 = (volume.real B) ^ 2) :
    spectralPair B Λ := by
  have hV_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin
  let e : (Fin d → ℝ) → Lp ℂ 2 (volume.restrict B) := fun ξ =>
    (exponentialCharacter_memLp hB_fin ξ).toLp (exponentialCharacter ξ)
  refine ⟨hBm.nullMeasurableSet, hB_pos, hB_fin, ?_, ?_⟩
  · intro u hu v hv huv
    rw [inner_expChar_eq_hatSet hB_fin u v]
    exact hortho u hu v hv huv
  · let S : Submodule ℂ (Lp ℂ 2 (volume.restrict B)) :=
      Submodule.span ℂ (Set.range fun u : Λ => e u.1)
    change S.topologicalClosure = ⊤
    rw [← S.orthogonal_orthogonal_eq_closure]
    rw [Submodule.orthogonal_eq_top_iff]
    rw [Submodule.eq_bot_iff]
    intro f hfS
    have hf_ortho_u : ∀ u : Λ, ⟪e u.1, f⟫ = 0 := fun u => by
      have huS : e u.1 ∈ S := Submodule.subset_span ⟨u, rfl⟩
      exact hfS (e u.1) huS
    have hf_zero_ae_z : ∀ᵐ z : Fin d → ℝ ∂volume, ⟪e z, f⟫ = 0 := by
      filter_upwards [hae] with z hz
      have hsumm := (bessel_tsum_of_ortho hB_pos hB_fin hortho z).1
      have hle_zero : ‖⟪e z, f⟫‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        by_cases hf0 : ‖f‖ = 0
        · rw [norm_eq_zero.mp hf0, inner_zero_right, norm_zero]; exact hε.le
        · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
          have hhas : HasSum (fun u : Λ => ‖hatSet B (z - u.1)‖ ^ 2) ((volume.real B) ^ 2) := by
            rw [← hz]; exact hsumm.hasSum
          have hhas' : Tendsto (fun s : Finset Λ => ∑ b ∈ s, ‖hatSet B (z - b.1)‖ ^ 2)
              atTop (𝓝 ((volume.real B) ^ 2)) := hhas
          have hδ_pos : 0 < volume.real B * (ε / ‖f‖) ^ 2 := by positivity
          rw [Metric.tendsto_atTop] at hhas'
          obtain ⟨F, hF⟩ := hhas' (volume.real B * (ε / ‖f‖) ^ 2) hδ_pos
          have hFdist := hF F le_rfl
          let D : Finset (Fin d → ℝ) := F.map ⟨Subtype.val, Subtype.val_injective⟩
          have hD_ortho : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → hatSet B (u - v) = 0 := by
            intro u hu v hv huv
            simp only [D, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
            obtain ⟨u', _, rfl⟩ := hu
            obtain ⟨v', _, rfl⟩ := hv
            exact hortho u'.1 u'.2 v'.1 v'.2 huv
          let p : Lp ℂ 2 (volume.restrict B) :=
            ∑ u ∈ D, (((volume.real B : ℂ)⁻¹ * ⟪e u, e z⟫) • e u)
          have hpf : ⟪p, f⟫ = 0 := by
            dsimp only [p, D]
            rw [Finset.sum_map, sum_inner]
            refine Finset.sum_eq_zero fun u _ => ?_
            rw [inner_smul_left, Function.Embedding.coeFn_mk, hf_ortho_u u, mul_zero]
          have hcs : ‖⟪e z, f⟫‖ ≤ ‖e z - p‖ * ‖f‖ := by
            have heq : ⟪e z, f⟫ = ⟪e z - p, f⟫ := by rw [inner_sub_left, hpf, sub_zero]
            rw [heq]
            exact norm_inner_le_norm (e z - p) f
          have hsum_eq : ∑ u ∈ D, ‖hatSet B (z - u)‖ ^ 2 = ∑ u ∈ F, ‖hatSet B (z - u.1)‖ ^ 2 := by
            simp [D]
          have hp_sq : ‖e z - p‖ ^ 2 ≤ (ε / ‖f‖) ^ 2 := by
            rw [bessel_sq_norm_eq hB_pos hB_fin D hD_ortho z, hsum_eq]
            have hdiff : (volume.real B) ^ 2 - ∑ u ∈ F, ‖hatSet B (z - u.1)‖ ^ 2 <
                volume.real B * (ε / ‖f‖) ^ 2 := by
              rw [Real.dist_eq, abs_lt] at hFdist
              linarith
            have hmul := mul_lt_mul_of_pos_left hdiff (inv_pos.mpr hV_pos)
            rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul] at hmul
            have hinv_sq : (volume.real B)⁻¹ * (volume.real B) ^ 2 = volume.real B := by
              rw [sq, ← mul_assoc, inv_mul_cancel₀ hV_pos.ne', one_mul]
            rw [hinv_sq] at hmul
            exact hmul.le
          have hp_le : ‖e z - p‖ ≤ ε / ‖f‖ := by
            nlinarith [norm_nonneg (e z - p), div_nonneg hε.le hf_pos.le]
          calc ‖⟪e z, f⟫‖ ≤ ‖e z - p‖ * ‖f‖ := hcs
            _ ≤ (ε / ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right hp_le hf_pos.le
            _ = ε := div_mul_cancel₀ ε hf_pos.ne'
      exact norm_le_zero_iff.mp hle_zero
    have hf_L1 : Integrable (fun x : Fin d → ℝ => (f : (Fin d → ℝ) → ℂ) x) (volume.restrict B) := by
      have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
      exact (Lp.memLp f).integrable one_le_two
    have hinner_eq : ∀ z : Fin d → ℝ, ⟪e z, f⟫ =
        ∫ x in B, exponentialCharacter (-z) x * (f : (Fin d → ℝ) → ℂ) x := fun z => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(exponentialCharacter_memLp hB_fin z).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
      have h1 := expChar_sub z 0 x
      simp only [zero_sub, expChar_zero, mul_one, Complex.star_def] at h1
      rw [← h1]
    have hcont_g : Continuous (fun z : Fin d → ℝ => ⟪e z, f⟫) := by
      simp_rw [hinner_eq]
      refine MeasureTheory.continuous_of_dominated (bound := fun x => ‖(f : (Fin d → ℝ) → ℂ) x‖)
        ?_ ?_ hf_L1.norm ?_
      · intro z
        exact (continuous_exponentialCharacter (-z)).aestronglyMeasurable.mul hf_L1.aestronglyMeasurable
      · intro z
        refine Eventually.of_forall fun x => ?_
        rw [norm_mul, norm_exponentialCharacter, one_mul]
      · refine Eventually.of_forall fun x => ?_
        unfold exponentialCharacter
        have hsum : Continuous (fun z : Fin d → ℝ => ∑ i : Fin d, (-z) i * x i) :=
          continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).neg).mul continuous_const
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hsum))).mul continuous_const
    have hf_zero_all : ∀ z : Fin d → ℝ, ⟪e z, f⟫ = 0 := by
      intro z
      by_contra hne
      have hopen : IsOpen {w : Fin d → ℝ | ⟪e w, f⟫ ≠ 0} := isOpen_ne.preimage hcont_g
      have hpos : 0 < volume {w : Fin d → ℝ | ⟪e w, f⟫ ≠ 0} := hopen.measure_pos volume ⟨z, hne⟩
      have hzero : volume {w : Fin d → ℝ | ⟪e w, f⟫ ≠ 0} = 0 := by
        simpa [ae_iff] using hf_zero_ae_z
      exact hpos.ne' hzero
    let h : (Fin d → ℝ) → ℂ := B.indicator (f : (Fin d → ℝ) → ℂ)
    have hh1 : Integrable h volume := (integrable_indicator_iff hBm).mpr hf_L1
    have hh2 : MemLp h 2 volume := by
      have h2 : MemLp (f : (Fin d → ℝ) → ℂ) 2 (volume.restrict B) := Lp.memLp f
      exact (memLp_indicator_iff_restrict hBm).mpr h2
    have hpl := plancherel_pi hh1 hh2
    have hF_zero : ∀ z : Fin d → ℝ, ∫ x : Fin d → ℝ, exponentialCharacter (-z) x * h x = 0 := fun z => by
      have h1 : (fun x : Fin d → ℝ => exponentialCharacter (-z) x * h x) =
          B.indicator (fun x => exponentialCharacter (-z) x * (f : (Fin d → ℝ) → ℂ) x) := by
        ext x; dsimp only [h]; by_cases hx : x ∈ B <;> simp [hx]
      rw [h1, integral_indicator hBm, ← hinner_eq z, hf_zero_all z]
    simp_rw [hF_zero] at hpl
    simp only [norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, lintegral_const, zero_mul] at hpl
    have hzero_ae : ∀ᵐ x : Fin d → ℝ ∂volume, ENNReal.ofReal (‖h x‖ ^ 2) = 0 :=
      (lintegral_eq_zero_iff' (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hh1.aestronglyMeasurable.norm.pow 2).aemeasurable)).mp hpl.symm
    have hf_ae_zero : (f : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict B] 0 := by
      change ∀ᵐ x : Fin d → ℝ ∂volume.restrict B, (f : (Fin d → ℝ) → ℂ) x = 0
      rw [ae_restrict_iff' hBm]
      filter_upwards [hzero_ae] with x hx hxB
      have hnorm0 : ‖h x‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
      have h0 : h x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
      simpa [h, hxB] using h0
    exact Lp.ext (hf_ae_zero.trans (Lp.coeFn_zero ℂ 2 (volume.restrict B)).symm)

end

/-! ### 2. Translating High-Density Finite Sets to Arbitrarily Small Local Deficit -/

private lemma setIntegral_comp_add_right {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (s : Set (Fin d → ℝ)) (z : Fin d → ℝ) :
    ∫ t in s, f (t + z) = ∫ x in (fun t : Fin d → ℝ => t + z) '' s, f x := by
  have hmp := measurePreserving_add_right (volume : Measure (Fin d → ℝ)) z
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight z).measurableEmbedding f
    ((fun t : Fin d → ℝ => t + z) '' s)
  rw [Set.preimage_image_eq s (add_left_injective z)] at h1
  exact h1

private lemma exists_translate_small_integral {m : ℕ} (hm : 0 < m)
    (g : (Fin m → ℝ) → ℝ) (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    {R M : ℕ} {L ε : ℝ} (hM : 0 < M) (hL_pos : 0 < L) (hε : 0 < ε)
    (hR_ge : 4 * m * M ≤ R)
    (hQbig_int_g : ∫ x in Set.Icc (fun _ : Fin m => -((R : ℝ) / 2 + L)) (fun _ : Fin m => ((R : ℝ) / 2 + L)), g x ≤
      (ε / (2 * (2 * (M : ℝ)) ^ m)) * (R : ℝ) ^ m) :
    ∃ t₀ : Fin m → ℝ,
      ∫ z in Set.Icc (fun _ : Fin m => -(M : ℝ)) (fun _ : Fin m => (M : ℝ)), g (t₀ + z) ≤ ε := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hR_ge_4mM : 4 * (m : ℝ) * (M : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
  have hR_pos : (0 : ℝ) < (R : ℝ) := by nlinarith
  have hQM_vol_pos : (0 : ℝ) < (2 * (M : ℝ)) ^ m := by positivity
  let ε₁ : ℝ := ε / (2 * (2 * (M : ℝ)) ^ m)
  let rBig : ℝ := (R : ℝ) / 2 + L
  let Q_big : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -rBig) (fun _ : Fin m => rBig)
  let r0 : ℝ := (R : ℝ) / 2 - (M : ℝ)
  have hr0_pos : 0 < r0 := by dsimp only [r0]; nlinarith
  let Q0 : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -r0) (fun _ : Fin m => r0)
  let QM : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -(M : ℝ)) (fun _ : Fin m => (M : ℝ))
  have hQbig_comp : IsCompact Q_big := isCompact_Icc
  have hQ0_comp : IsCompact Q0 := isCompact_Icc
  have hQM_comp : IsCompact QM := isCompact_Icc
  have hQbig_int : IntegrableOn g Q_big volume := hg_cont.continuousOn.integrableOn_compact hQbig_comp
  have hQ0_vol : volume.real Q0 = ((R : ℝ) - 2 * (M : ℝ)) ^ m := by
    dsimp only [Q0]
    rw [volume_Icc_pi_real_eq (fun _ => by linarith)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; dsimp only [r0]; ring
  have hQ0_vol_ge : (1 / 2 : ℝ) * (R : ℝ) ^ m ≤ volume.real Q0 := by
    rw [hQ0_vol]
    have hx0 : 0 ≤ 2 * (M : ℝ) / (R : ℝ) := by positivity
    have hx1 : 2 * (M : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr (by nlinarith)
    have hbern := bernoulli_sub_le m hx0 hx1
    have hmx : (m : ℝ) * (2 * (M : ℝ) / (R : ℝ)) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hR_pos two_pos]; linarith
    have h1 : (1 / 2 : ℝ) ≤ (1 - 2 * (M : ℝ) / (R : ℝ)) ^ m := by linarith
    have h2 : (1 - 2 * (M : ℝ) / (R : ℝ)) ^ m * (R : ℝ) ^ m = ((R : ℝ) - 2 * (M : ℝ)) ^ m := by
      rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hR_pos.ne']
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hR_pos.le m)
  have hQ0_vol_pos : 0 < volume.real Q0 := lt_of_lt_of_le (by positivity) hQ0_vol_ge
  have hQM_vol : volume.real QM = (2 * (M : ℝ)) ^ m := by
    dsimp only [QM]
    rw [volume_Icc_pi_real_eq (fun _ => by linarith)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; ring
  have hfub_int : Integrable (Function.uncurry fun t z : Fin m → ℝ => g (t + z))
      ((volume.restrict Q0).prod (volume.restrict QM)) := by
    rw [Measure.prod_restrict]
    exact (hg_cont.comp continuous_add).continuousOn.integrableOn_compact (hQ0_comp.prod hQM_comp)
  have havg_le : ∫ t in Q0, (∫ z in QM, g (t + z)) ≤ volume.real Q0 * ε := by
    rw [MeasureTheory.integral_integral_swap hfub_int]
    have hinner_le : ∀ z ∈ QM, ∫ t in Q0, g (t + z) ≤ ε₁ * (R : ℝ) ^ m := fun z hz => by
      have hsub_Q : (fun t : Fin m → ℝ => t + z) '' Q0 ⊆ Q_big := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have ht1 : -r0 ≤ t i := ht.1 i
          have hz1 : -(M : ℝ) ≤ z i := hz.1 i
          change -rBig ≤ t i + z i
          dsimp only [rBig, r0] at ht1 ⊢; linarith only [ht1, hz1, hL_pos]
        · have ht2 : t i ≤ r0 := ht.2 i
          have hz2 : z i ≤ (M : ℝ) := hz.2 i
          change t i + z i ≤ rBig
          dsimp only [rBig, r0] at ht2 ⊢; linarith only [ht2, hz2, hL_pos]
      rw [setIntegral_comp_add_right g Q0 z]
      exact le_trans (setIntegral_mono_set hQbig_int (Eventually.of_forall hg_nonneg)
        hsub_Q.eventuallyLE) hQbig_int_g
    calc ∫ z in QM, (∫ t in Q0, g (t + z))
        ≤ ∫ _z in QM, (ε₁ * (R : ℝ) ^ m) := by
          refine setIntegral_mono_on ?_ (integrableOn_const hQM_comp.measure_lt_top.ne)
            measurableSet_Icc hinner_le
          exact hfub_int.swap.integral_prod_left
      _ = (2 * (M : ℝ)) ^ m * (ε₁ * (R : ℝ) ^ m) := by
          rw [setIntegral_const, smul_eq_mul, hQM_vol]
      _ = ((1 / 2 : ℝ) * (R : ℝ) ^ m) * ε := by
          dsimp only [ε₁]; field_simp [hQM_vol_pos.ne']
      _ ≤ volume.real Q0 * ε := mul_le_mul_of_nonneg_right hQ0_vol_ge hε.le
  have hex_t : ∃ t₀ ∈ Q0, ∫ z in QM, g (t₀ + z) ≤ ε := by
    by_contra hall
    push Not at hall
    have hgt : volume.real Q0 * ε < ∫ t in Q0, (∫ z in QM, g (t + z)) := by
      have hconst_eq : volume.real Q0 * ε = ∫ _t in Q0, ε := by rw [setIntegral_const, smul_eq_mul]
      rw [hconst_eq]
      have hInt_inner : Integrable (fun t : Fin m → ℝ => ∫ z in QM, g (t + z)) (volume.restrict Q0) :=
        hfub_int.integral_prod_left
      have hInt_const : Integrable (fun _ : Fin m → ℝ => ε) (volume.restrict Q0) :=
        integrableOn_const hQ0_comp.measure_lt_top.ne
      have hQ0_pos_enn : 0 < volume Q0 := by
        by_contra h0
        have hze : volume Q0 = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
        simp [Measure.real, hze] at hQ0_vol_pos
      have hdiff_pos : 0 < ∫ t in Q0, ((∫ z in QM, g (t + z)) - ε) := by
        refine (integral_pos_iff_support_of_nonneg_ae ?_ (hInt_inner.sub hInt_const)).mpr ?_
        · change ∀ᵐ t : Fin m → ℝ ∂volume.restrict Q0, 0 ≤ (∫ z in QM, g (t + z)) - ε
          rw [ae_restrict_iff' measurableSet_Icc]
          exact Eventually.of_forall fun t ht => sub_nonneg.mpr (hall t ht).le
        · have hsupp : Q0 ⊆ Function.support (fun t : Fin m → ℝ => (∫ z in QM, g (t + z)) - ε) := fun t ht =>
            sub_ne_zero.mpr (hall t ht).ne'
          rw [Measure.restrict_apply' measurableSet_Icc]
          exact lt_of_lt_of_le hQ0_pos_enn (measure_mono (Set.subset_inter hsupp Subset.rfl))
      rw [integral_sub hInt_inner hInt_const] at hdiff_pos
      linarith
    linarith
  obtain ⟨t₀, _, ht₀⟩ := hex_t
  exact ⟨t₀, ht₀⟩

private lemma exists_small_deficit_finset {m : ℕ} (hm : 0 < m) {B : Set (Fin m → ℝ)}
    (hBm : MeasurableSet B) (hB_pos : 0 < volume B) (hB_fin : volume B ≠ ⊤)
    (hdens : ∀ k : ℕ, 0 < k → ∃ R : ℕ, k ≤ R ∧ ∃ D : Finset (Fin m → ℝ),
      (∀ u ∈ D, ∀ i : Fin m, |u i| ≤ (R : ℝ) / 2) ∧
      (∀ u ∈ D, ∀ v ∈ D, u ≠ v → (∫ z in B, exponentialCharacter (v - u) z) = 0) ∧
      (k : ℝ) ^ 2 * volume.real B * (R : ℝ) ^ m ≤ ((k : ℝ) + 1) ^ 2 * (D.card : ℝ))
    (M : ℕ) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (Fin m → ℝ),
      (∀ u ∈ E, ∀ v ∈ E, u ≠ v → hatSet B (u - v) = 0) ∧
      ∫ z in Set.Icc (fun _ : Fin m => -(M : ℝ)) (fun _ : Fin m => (M : ℝ)),
          ((volume.real B) ^ 2 - ∑ u ∈ E, ‖hatSet B (z - u)‖ ^ 2) ≤ ε := by
  let V : ℝ := volume.real B
  have hV_pos : 0 < V := ENNReal.toReal_pos hB_pos.ne' hB_fin
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hQM_vol_pos : (0 : ℝ) < (2 * (M : ℝ)) ^ m := by positivity
  let ε₁ : ℝ := ε / (2 * (2 * (M : ℝ)) ^ m)
  have hε₁_pos : 0 < ε₁ := by positivity
  let η : ℝ := ε₁ / (4 * V)
  have hη_pos : 0 < η := by positivity
  obtain ⟨L, hL_pos, htail_enn⟩ := hatSet_tail_small hBm hB_fin hη_pos
  have hint_sq := integrable_norm_sq_hatSet hBm hB_fin
  have hpl_real : ∫ y : Fin m → ℝ, ‖hatSet B y‖ ^ 2 = V := by
    have h1 := plancherel_hatSet hBm hB_fin
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_toReal hB_fin] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) hV_pos.le).mp h1
  have hball_ge : V - η ≤ ∫ y in {y : Fin m → ℝ | ‖y‖ ≤ L}, ‖hatSet B y‖ ^ 2 := by
    let S_in : Set (Fin m → ℝ) := {y : Fin m → ℝ | ‖y‖ ≤ L}
    let S_out : Set (Fin m → ℝ) := {y : Fin m → ℝ | L ≤ ‖y‖}
    have hSin_m : MeasurableSet S_in := (isClosed_le continuous_norm continuous_const).measurableSet
    have hSout_m : MeasurableSet S_out := (isClosed_le continuous_const continuous_norm).measurableSet
    have htail_real : ∫ y in S_out, ‖hatSet B y‖ ^ 2 ≤ η := by
      have h1 : ENNReal.ofReal (∫ y in S_out, ‖hatSet B y‖ ^ 2) =
          ∫⁻ y in S_out, ENNReal.ofReal (‖hatSet B y‖ ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal hint_sq.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      rw [← h1] at htail_enn
      exact (ENNReal.ofReal_le_ofReal_iff hη_pos.le).mp htail_enn
    have hcompl_sub : S_inᶜ ⊆ S_out := fun y hy => by
      simp only [S_in, S_out, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
      exact hy.le
    have hcompl_le : ∫ y in S_inᶜ, ‖hatSet B y‖ ^ 2 ≤ ∫ y in S_out, ‖hatSet B y‖ ^ 2 :=
      setIntegral_mono_set hint_sq.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
        hcompl_sub.eventuallyLE
    have hadd := integral_add_compl hSin_m hint_sq
    linarith
  have hpow_lim : Tendsto (fun k : ℕ => (1 + 2 * L / (k : ℝ)) ^ m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 + 2 * L / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h1.pow m
  have hfrac_lim : Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) =
        fun k : ℕ => (1 - 1 / ((k : ℝ) + 1)) ^ 2 := by
      ext k; have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      congr 1; field_simp [hne]; ring
    rw [heq]; simpa using h1.pow 2
  have hEv1 : ∀ᶠ k : ℕ in atTop, V ^ 2 * ((1 + 2 * L / (k : ℝ)) ^ m - 1) ≤ ε₁ / 4 := by
    have ht : Tendsto (fun k : ℕ => V ^ 2 * ((1 + 2 * L / (k : ℝ)) ^ m - 1)) atTop (𝓝 0) := by
      simpa using (hpow_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (V ^ 2)
    exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 4))).mono fun _ h => h.le
  have hEv2 : ∀ᶠ k : ℕ in atTop, V ^ 2 * (1 - ((k : ℝ) / ((k : ℝ) + 1)) ^ 2) ≤ ε₁ / 4 := by
    have ht : Tendsto (fun k : ℕ => V ^ 2 * (1 - ((k : ℝ) / ((k : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hfrac_lim).const_mul (V ^ 2)
    exact (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 4))).mono fun _ h => h.le
  have hEv3 : ∀ᶠ k : ℕ in atTop, 4 * m * M ≤ k ∧ 0 < k :=
    (eventually_ge_atTop (max (4 * m * M) 1)).mono fun k hk =>
      ⟨le_trans (le_max_left _ _) hk, lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hk)⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := (hEv1.and (hEv2.and hEv3)).exists
  obtain ⟨R, hRk, D, hD_box, hD_ortho_raw, hD_card⟩ := hdens k hk3.2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < R := lt_of_lt_of_le hk3.2 hRk
    exact_mod_cast this
  have hk_le_R : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRk
  have hD_ortho : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → hatSet B (u - v) = 0 := fun u hu v hv huv => by
    have h1 := hD_ortho_raw u hu v hv huv
    unfold hatSet; rw [neg_sub]; exact h1
  let g : (Fin m → ℝ) → ℝ := fun x => V ^ 2 - ∑ u ∈ D, ‖hatSet B (x - u)‖ ^ 2
  have hg_cont : Continuous g :=
    continuous_const.sub (continuous_finsetSum D fun u _ =>
      ((continuous_hatSet hB_fin).comp (continuous_id.sub continuous_const)).norm.pow 2)
  have hg_nonneg : ∀ x : Fin m → ℝ, 0 ≤ g x := fun x =>
    sub_nonneg.mpr (bessel_finset_of_ortho hB_pos hB_fin D hD_ortho x)
  let rBig : ℝ := (R : ℝ) / 2 + L
  let Q_big : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -rBig) (fun _ : Fin m => rBig)
  have hQbig_vol : volume.real Q_big = ((R : ℝ) + 2 * L) ^ m := by
    dsimp only [Q_big]
    rw [volume_Icc_pi_real_eq (fun _ => by dsimp only [rBig]; linarith)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; dsimp only [rBig]; ring
  have hQbig_int_g : ∫ x in Q_big, g x ≤ ε₁ * (R : ℝ) ^ m := by
    have hint_const : IntegrableOn (fun _ : Fin m → ℝ => V ^ 2) Q_big volume :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have hint_term : ∀ u ∈ D, IntegrableOn (fun x : Fin m → ℝ => ‖hatSet B (x - u)‖ ^ 2) Q_big volume :=
      fun u _ => (((continuous_hatSet hB_fin).comp (continuous_id.sub continuous_const)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hsub_int : ∫ x in Q_big, g x =
        V ^ 2 * ((R : ℝ) + 2 * L) ^ m - ∑ u ∈ D, ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 := by
      dsimp only [g]
      rw [integral_sub hint_const (integrable_finsetSum D hint_term),
        integral_finsetSum D hint_term, setIntegral_const, smul_eq_mul, hQbig_vol, mul_comm]
    have hterm_ge : ∀ u ∈ D, V - η ≤ ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 := fun u hu => by
      have hmp := measurePreserving_add_right (volume : Measure (Fin m → ℝ)) u
      have hsub_set : (fun y : Fin m → ℝ => y + u) ⁻¹' Q_big ⊇ {y : Fin m → ℝ | ‖y‖ ≤ L} := by
        intro y hy
        simp only [Set.mem_preimage, Q_big, Set.mem_Icc, Pi.le_def]
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have hyi : |y i| ≤ L := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) hy
          have hui : |u i| ≤ (R : ℝ) / 2 := hD_box u hu i
          have h1 := (abs_le.mp hyi).1
          have h2 := (abs_le.mp hui).1
          dsimp only [rBig]; simp only [Pi.add_apply]; linarith
        · have hyi : |y i| ≤ L := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) hy
          have hui : |u i| ≤ (R : ℝ) / 2 := hD_box u hu i
          have h1 := (abs_le.mp hyi).2
          have h2 := (abs_le.mp hui).2
          dsimp only [rBig]; simp only [Pi.add_apply]; linarith
      have htrans : ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 =
          ∫ y in (fun y : Fin m → ℝ => y + u) ⁻¹' Q_big, ‖hatSet B y‖ ^ 2 := by
        have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight u).measurableEmbedding
          (fun x => ‖hatSet B (x - u)‖ ^ 2) Q_big
        rw [← h1]
        refine setIntegral_congr_fun ((isClosed_Icc.preimage (continuous_id.add continuous_const)).measurableSet)
          fun y _ => by simp
      rw [htrans]
      exact le_trans hball_ge (setIntegral_mono_set hint_sq.integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _) hsub_set.eventuallyLE)
    have hsum_ge : (D.card : ℝ) * (V - η) ≤ ∑ u ∈ D, ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 := by
      calc (D.card : ℝ) * (V - η) = ∑ _u ∈ D, (V - η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ D, ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 := Finset.sum_le_sum hterm_ge
    have hD_card_ge : ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * V * (R : ℝ) ^ m ≤ (D.card : ℝ) := by
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hk1_pos)]
      linarith
    have hR_pow_le : ((R : ℝ) + 2 * L) ^ m ≤ (1 + 2 * L / (k : ℝ)) ^ m * (R : ℝ) ^ m := by
      have hbase : (R : ℝ) + 2 * L ≤ (1 + 2 * L / (k : ℝ)) * (R : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk3.2
        have hdiv : 2 * L / (R : ℝ) ≤ 2 * L / (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hk_pos hk_le_R
        have h1 := mul_le_mul_of_nonneg_right hdiv hR_pos.le
        rw [div_mul_cancel₀ _ hR_pos.ne'] at h1
        linarith
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase m
    have hprod_ge : ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * V * (V - η) * (R : ℝ) ^ m ≤
        ∑ u ∈ D, ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 := by
      by_cases hVη : 0 ≤ V - η
      · have h1 := mul_le_mul_of_nonneg_right hD_card_ge hVη
        linarith
      · have hneg : V - η < 0 := not_le.mp hVη
        have h1 : ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * V * (V - η) * (R : ℝ) ^ m ≤ 0 := by
          have : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * V * (R : ℝ) ^ m := by positivity
          nlinarith
        have hsum_nn : 0 ≤ ∑ u ∈ D, ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 :=
          Finset.sum_nonneg fun u _ => integral_nonneg fun _ => sq_nonneg _
        linarith
    calc ∫ x in Q_big, g x
        = V ^ 2 * ((R : ℝ) + 2 * L) ^ m - ∑ u ∈ D, ∫ x in Q_big, ‖hatSet B (x - u)‖ ^ 2 := hsub_int
      _ ≤ V ^ 2 * ((1 + 2 * L / (k : ℝ)) ^ m * (R : ℝ) ^ m) -
          ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * V * (V - η) * (R : ℝ) ^ m := by
          linarith [mul_le_mul_of_nonneg_left hR_pow_le (sq_nonneg V), hprod_ge]
      _ = (V ^ 2 * (1 + 2 * L / (k : ℝ)) ^ m - ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 * V * (V - η)) * (R : ℝ) ^ m := by
          ring
      _ ≤ ε₁ * (R : ℝ) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR_pos.le m)
          have hVη_eq : V * η = ε₁ / 4 := by dsimp only [η]; field_simp [hV_pos.ne']
          have hfrac_le1 : ((k : ℝ) / ((k : ℝ) + 1)) ^ 2 ≤ 1 := by
            have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
          nlinarith [hk1, hk2, hVη_eq, hfrac_le1, hε₁_pos]
  -- Average over translates via `exists_translate_small_integral`
  obtain ⟨t₀, ht₀⟩ := exists_translate_small_integral hm g hg_cont hg_nonneg hM hL_pos hε
    (le_trans hk3.1 hRk) hQbig_int_g
  let E : Finset (Fin m → ℝ) := D.image (fun u => u - t₀)
  refine ⟨E, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [E, Finset.mem_image] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have hne : u' ≠ v' := fun h => huv (by rw [h])
    have heq : (u' - t₀) - (v' - t₀) = u' - v' := by abel
    rw [heq]
    exact hD_ortho u' hu' v' hv' hne
  · have hsum_eq : ∀ z : Fin m → ℝ, ∑ w ∈ E, ‖hatSet B (z - w)‖ ^ 2 =
        ∑ u ∈ D, ‖hatSet B ((t₀ + z) - u)‖ ^ 2 := fun z => by
      dsimp only [E]
      rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq : z - (u - t₀) = (t₀ + z) - u := by ext i; simp; ring
      rw [heq]
    simpa only [g, hsum_eq] using ht₀

/-! ### 3. Compactness Extraction (`E_n → Λ`) and Proof of `R2.H1` -/

theorem r2_h1_main (m : ℕ) (hm : 0 < m) (B : Set (Fin m → ℝ))
    (hBbd : Bornology.IsBounded B) (hBm : MeasurableSet B) (hBreal : 0 < volume.real B)
    (hdens : ∀ k : ℕ, 0 < k → ∃ R : ℕ, k ≤ R ∧ ∃ D : Finset (Fin m → ℝ),
      (∀ u ∈ D, ∀ i : Fin m, |u i| ≤ (R : ℝ) / 2) ∧
      (∀ u ∈ D, ∀ v ∈ D, u ≠ v → (∫ z in B, exponentialCharacter (v - u) z) = 0) ∧
      (k : ℝ) ^ 2 * volume.real B * (R : ℝ) ^ m ≤ ((k : ℝ) + 1) ^ 2 * (D.card : ℝ)) :
    isSpectral B := by
  classical
  let V : ℝ := volume.real B
  have hB_fin : volume B ≠ ⊤ := hBbd.measure_lt_top.ne
  have hB_pos : 0 < volume B := by
    by_contra h0
    have hze : volume B = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    simp [Measure.real, hze] at hBreal
  have hcont_hat := continuous_hatSet hB_fin
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ u v : Fin m → ℝ, hatSet B (u - v) = 0 → δ ≤ ‖u - v‖ := by
    have h0 : hatSet B 0 ≠ 0 := by
      rw [hatSet_zero]
      exact Complex.ofReal_ne_zero.mpr hBreal.ne'
    have hopen : IsOpen {ξ : Fin m → ℝ | hatSet B ξ ≠ 0} := isOpen_ne.preimage hcont_hat
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    refine ⟨δ, hδ_pos, fun u v huv => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : u - v ∈ Metric.ball (0 : Fin m → ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hlt
    exact hball hmem huv
  obtain ⟨δ, hδ_pos, hsep_univ⟩ := hδ_ex
  have hEx_seq : ∀ n : ℕ, ∃ E : Finset (Fin m → ℝ),
      (∀ u ∈ E, ∀ v ∈ E, u ≠ v → hatSet B (u - v) = 0) ∧
      ∫ z in Set.Icc (fun _ : Fin m => -((n : ℝ) + 1)) (fun _ : Fin m => ((n : ℝ) + 1)),
          (V ^ 2 - ∑ u ∈ E, ‖hatSet B (z - u)‖ ^ 2) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have h := exists_small_deficit_finset hm hBm hB_pos hB_fin hdens (n + 1) (Nat.succ_pos n)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    simpa [Nat.cast_add, Nat.cast_one] using h
  choose E hE_ortho hE_def using hEx_seq
  let Box : ℕ → Set (Fin m → ℝ) := fun j =>
    Set.Icc (fun _ : Fin m => -((j : ℝ) + 1)) (fun _ : Fin m => ((j : ℝ) + 1))
  have hBox_mem : ∀ (j : ℕ) (x : Fin m → ℝ), x ∈ Box j ↔ ∀ i : Fin m, |x i| ≤ (j : ℝ) + 1 := fun j x => by
    simp only [Box, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have hBox_zero : ∀ j : ℕ, (0 : Fin m → ℝ) ∈ Box j := fun j =>
    (hBox_mem j 0).mpr fun _ => by simp; positivity
  let K : ℕ → ℕ := fun j => Nat.ceil (((2 * ((j : ℝ) + 1) + δ) / δ) ^ m)
  have hcard_le : ∀ n j : ℕ, ((E n).filter (fun u => u ∈ Box j)).card ≤ K j := fun n j => by
    classical
    let F := (E n).filter (fun u => u ∈ Box j)
    have hF_sep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → δ ≤ ‖u - v‖ := fun u hu v hv huv =>
      hsep_univ u v (hE_ortho n u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
    have hF_box : ∀ u ∈ F, ∀ i : Fin m, |u i - (0 : Fin m → ℝ) i| ≤ (j : ℝ) + 1 := fun u hu i => by
      simp only [Pi.zero_apply, sub_zero]
      exact (hBox_mem j u).mp (Finset.mem_filter.mp hu).2 i
    have h1 := card_box_le_of_sep hδ_pos (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) hF_sep hF_box
    have h2 : (F.card : ℝ) ≤ (K j : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  let X := ∀ j : ℕ, Fin (K j) → Bool × (Box j)
  have : ∀ j : ℕ, CompactSpace (Box j) := fun j => isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace X := Pi.compactSpace
  have : FirstCountableTopology X := inferInstance
  let encode : ℕ → X := fun n j =>
    let F := (E n).filter (fun u => u ∈ Box j)
    let Lf := F.toList
    fun i =>
      if hi : i.1 < Lf.length then
        let u := Lf.get ⟨i.1, hi⟩
        have huF : u ∈ F := Finset.mem_toList.mp (List.get_mem Lf ⟨i.1, hi⟩)
        (true, ⟨u, (Finset.mem_filter.mp huF).2⟩)
      else
        (false, ⟨0, hBox_zero j⟩)
  have henc_mem : ∀ (n j : ℕ) (i : Fin (K j)),
      (encode n j i).1 = true → (encode n j i).2.1 ∈ E n := fun n j i htr => by
    dsimp only [encode] at htr ⊢
    split_ifs at htr ⊢ with hi
    · exact (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem _ ⟨i.1, hi⟩))).1
  have henc_inj : ∀ (n j : ℕ) (i₁ i₂ : Fin (K j)),
      (encode n j i₁).1 = true → (encode n j i₂).1 = true → i₁ ≠ i₂ →
      (encode n j i₁).2.1 ≠ (encode n j i₂).2.1 := fun n j i₁ i₂ h1 h2 hne => by
    dsimp only [encode] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with hi1 hi2
    · intro heq
      have hnd : ((E n).filter (fun u => u ∈ Box j)).toList.Nodup := Finset.nodup_toList _
      have hfin := (List.nodup_iff_injective_get.mp hnd) heq
      exact hne (Fin.ext (Fin.mk.inj hfin))
  have henc_sum : ∀ (n j : ℕ) (z : Fin m → ℝ),
      ∑ i : Fin (K j), (if (encode n j i).1 = true then ‖hatSet B (z - (encode n j i).2.1)‖ ^ 2 else 0) =
        ∑ u ∈ (E n).filter (fun u => u ∈ Box j), ‖hatSet B (z - u)‖ ^ 2 := fun n j z => by
    let F := (E n).filter (fun u => u ∈ Box j)
    let Lf := F.toList
    have hlen : Lf.length ≤ K j := by simpa [Lf, F, Finset.length_toList] using hcard_le n j
    have h1 : ∑ i : Fin (K j), (if (encode n j i).1 = true then ‖hatSet B (z - (encode n j i).2.1)‖ ^ 2 else 0) =
        ∑ i : Fin Lf.length, ‖hatSet B (z - Lf[i.1])‖ ^ 2 := by
      let emb : Fin Lf.length ↪ Fin (K j) :=
        ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hlen⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
      have henc_pos : ∀ (i : Fin (K j)) (hi : i.1 < Lf.length),
          (encode n j i).1 = true ∧ (encode n j i).2.1 = Lf[i.1] := fun i hi => by
        dsimp only [encode]
        rw [dif_pos (show i.1 < ((E n).filter (fun u => u ∈ Box j)).toList.length from hi)]
        exact ⟨rfl, List.get_eq_getElem⟩
      have henc_neg : ∀ i : Fin (K j), ¬ (i.1 < Lf.length) → (encode n j i).1 = false := fun i hge => by
        dsimp only [encode]
        rw [dif_neg (show ¬ (i.1 < ((E n).filter (fun u => u ∈ Box j)).toList.length) from hge)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨h1i, h2i⟩ := henc_pos (emb i) i.2
        rw [h1i, h2i]
        rfl
      · intro i _ hnot
        have hge : ¬ (i.1 < Lf.length) := by
          intro hlt
          apply hnot
          rw [Finset.mem_map]
          exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        rw [henc_neg i hge]; rfl
    have h2 : ∑ i : Fin Lf.length, ‖hatSet B (z - Lf[i.1])‖ ^ 2 =
        (Lf.map fun u => ‖hatSet B (z - u)‖ ^ 2).sum := by
      rw [← List.ofFn_getElem_eq_map (l := Lf) (f := fun u => ‖hatSet B (z - u)‖ ^ 2), List.sum_ofFn]
    have h3 : (Lf.map fun u => ‖hatSet B (z - u)‖ ^ 2).sum = ∑ u ∈ F, ‖hatSet B (z - u)‖ ^ 2 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [h1, h2, h3]
  obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.isSeqCompact (fun n => Set.mem_univ (encode n))
  have hlim_coord : ∀ (j : ℕ) (i : Fin (K j)),
      Tendsto (fun n => encode (φ n) j i) atTop (𝓝 (L j i)) := fun j i => by
    have h1 : Tendsto (fun n => encode (φ n) j) atTop (𝓝 (L j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hφ_lim
    exact (continuous_apply i).continuousAt.tendsto.comp h1
  have hlim_bool : ∀ (j : ℕ) (i : Fin (K j)),
      ∀ᶠ n in atTop, (encode (φ n) j i).1 = (L j i).1 := fun j i => by
    have h1 : Tendsto (fun n => (encode (φ n) j i).1) atTop (𝓝 (L j i).1) :=
      continuous_fst.continuousAt.tendsto.comp (hlim_coord j i)
    rw [nhds_discrete] at h1
    exact h1 (Set.mem_singleton (L j i).1)
  have hlim_pt : ∀ (j : ℕ) (i : Fin (K j)),
      Tendsto (fun n => (encode (φ n) j i).2.1) atTop (𝓝 (L j i).2.1) := fun j i =>
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp (hlim_coord j i)
  let Λ : Set (Fin m → ℝ) := {u | ∃ (j : ℕ) (i : Fin (K j)), (L j i).1 = true ∧ (L j i).2.1 = u}
  have hΛ_ortho : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → hatSet B (u - v) = 0 := by
    rintro u ⟨j₁, i₁, h1t, rfl⟩ v ⟨j₂, i₂, h2t, rfl⟩ huv
    have hev_b1 := hlim_bool j₁ i₁
    have hev_b2 := hlim_bool j₂ i₂
    have hev_ne : ∀ᶠ n in atTop, (encode (φ n) j₁ i₁).2.1 ≠ (encode (φ n) j₂ i₂).2.1 := by
      have hsub := (hlim_pt j₁ i₁).sub (hlim_pt j₂ i₂)
      have hopen : IsOpen {w : Fin m → ℝ | w ≠ 0} := isOpen_ne
      exact (hsub.eventually (hopen.mem_nhds (sub_ne_zero.mpr huv))).mono fun _ h => sub_ne_zero.mp h
    have hev_zero : ∀ᶠ n in atTop, hatSet B ((encode (φ n) j₁ i₁).2.1 - (encode (φ n) j₂ i₂).2.1) = 0 := by
      filter_upwards [hev_b1, hev_b2, hev_ne] with n hb1 hb2 hne
      rw [h1t] at hb1; rw [h2t] at hb2
      exact hE_ortho (φ n) _ (henc_mem (φ n) j₁ i₁ hb1) _ (henc_mem (φ n) j₂ i₂ hb2) hne
    have hhat_lim : Tendsto (fun n => hatSet B ((encode (φ n) j₁ i₁).2.1 - (encode (φ n) j₂ i₂).2.1))
        atTop (𝓝 (hatSet B ((L j₁ i₁).2.1 - (L j₂ i₂).2.1))) :=
      hcont_hat.continuousAt.tendsto.comp ((hlim_pt j₁ i₁).sub (hlim_pt j₂ i₂))
    exact tendsto_nhds_unique hhat_lim (tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm))
  have hL_inj : ∀ (j : ℕ) (i₁ i₂ : Fin (K j)),
      (L j i₁).1 = true → (L j i₂).1 = true → i₁ ≠ i₂ → (L j i₁).2.1 ≠ (L j i₂).2.1 := by
    intro j i₁ i₂ h1t h2t hne heq
    have hnorm_lim : Tendsto (fun n => ‖(encode (φ n) j i₁).2.1 - (encode (φ n) j i₂).2.1‖)
        atTop (𝓝 0) := by
      have h1 := ((hlim_pt j i₁).sub (hlim_pt j i₂)).norm
      simpa [heq] using h1
    have hev_ge : ∀ᶠ n in atTop, δ ≤ ‖(encode (φ n) j i₁).2.1 - (encode (φ n) j i₂).2.1‖ := by
      filter_upwards [hlim_bool j i₁, hlim_bool j i₂] with n hb1 hb2
      rw [h1t] at hb1; rw [h2t] at hb2
      have hu1 := henc_mem (φ n) j i₁ hb1
      have hu2 := henc_mem (φ n) j i₂ hb2
      have hne_pt := henc_inj (φ n) j i₁ i₂ hb1 hb2 hne
      exact hsep_univ _ _ (hE_ortho (φ n) _ hu1 _ hu2 hne_pt)
    have hle0 : δ ≤ 0 := ge_of_tendsto hnorm_lim hev_ge
    linarith
  have hΛ_cnt : Λ.Countable := by
    have hsepΛ : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → δ ≤ ‖u - v‖ := fun u hu v hv huv =>
      hsep_univ u v (hΛ_ortho u hu v hv huv)
    exact countable_of_sep hδ_pos hsepΛ
  have : Countable Λ := hΛ_cnt.to_subtype
  have hsum_meas : Measurable (fun z : Fin m → ℝ => ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) := by
    have heq : (fun z : Fin m → ℝ => ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) =
        fun z => (∑' u : Λ, ENNReal.ofReal (‖hatSet B (z - u.1)‖ ^ 2)).toReal := by
      ext z
      have hsumm := (bessel_tsum_of_ortho hB_pos hB_fin hΛ_ortho z).1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm,
        ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]
    rw [heq]
    refine ENNReal.measurable_toReal.comp (Measurable.tsum fun u : Λ => ?_)
    exact ENNReal.continuous_ofReal.measurable.comp
      (((hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable)
  have hae_box : ∀ M : ℕ, 0 < M →
      ∫ z in Set.Icc (fun _ : Fin m => -(M : ℝ)) (fun _ : Fin m => (M : ℝ)),
          (V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) ≤ 0 := by
    intro M hM
    let QM : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => -(M : ℝ)) (fun _ : Fin m => (M : ℝ))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hCpack_pos : 0 < ((2 * (M : ℝ) + δ) / δ) ^ m := by positivity
    let η : ℝ := ε / (2 * ((2 * (M : ℝ) + δ) / δ) ^ m)
    have hη_pos : 0 < η := by positivity
    obtain ⟨Ltail, hLtail_pos, htail_enn⟩ := hatSet_tail_small hBm hB_fin hη_pos
    obtain ⟨j, hj⟩ := exists_nat_gt ((M : ℝ) + Ltail)
    have hsub_sum : ∀ z : Fin m → ℝ,
        ∑ i : Fin (K j), (if (L j i).1 = true then ‖hatSet B (z - (L j i).2.1)‖ ^ 2 else 0) ≤
          ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 := fun z => by
      classical
      let act : Finset (Fin (K j)) := Finset.univ.filter (fun i => (L j i).1 = true)
      have hact_sum : ∑ i : Fin (K j), (if (L j i).1 = true then ‖hatSet B (z - (L j i).2.1)‖ ^ 2 else 0) =
          ∑ i ∈ act, ‖hatSet B (z - (L j i).2.1)‖ ^ 2 := by
        rw [Finset.sum_filter]
      rw [hact_sum]
      let f_emb : {i : Fin (K j) // i ∈ act} → Λ := fun i =>
        ⟨(L j i.1).2.1, ⟨j, i.1, (Finset.mem_filter.mp i.2).2, rfl⟩⟩
      have hf_inj : Function.Injective f_emb := fun a b hab => by
        apply Subtype.ext
        by_contra hne
        exact hL_inj j a.1 b.1 (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2 hne
          (Subtype.mk.inj hab)
      let FΛ : Finset Λ := act.attach.map ⟨f_emb, hf_inj⟩
      have hF_sum : ∑ i ∈ act, ‖hatSet B (z - (L j i).2.1)‖ ^ 2 =
          ∑ u ∈ FΛ, ‖hatSet B (z - u.1)‖ ^ 2 := by
        dsimp only [FΛ]; rw [Finset.sum_map]
        simpa [f_emb] using (Finset.sum_attach act fun i => ‖hatSet B (z - (L j i).2.1)‖ ^ 2).symm
      rw [hF_sum]
      exact Summable.sum_le_tsum FΛ (fun _ _ => sq_nonneg _)
        (bessel_tsum_of_ortho hB_pos hB_fin hΛ_ortho z).1
    have hInt_Λ : IntegrableOn (fun z : Fin m → ℝ => V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) QM volume := by
      refine (integrableOn_const (C := V ^ 2) isCompact_Icc.measure_lt_top.ne).mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact (measurable_const.sub hsum_meas).aestronglyMeasurable
      · have h1 : ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 ≤ V ^ 2 :=
          (bessel_tsum_of_ortho hB_pos hB_fin hΛ_ortho z).2
        have h2 : 0 ≤ ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
        rw [Real.norm_of_nonneg (by linarith)]
        linarith
    have hInt_Lj : IntegrableOn (fun z : Fin m → ℝ =>
        V ^ 2 - ∑ i : Fin (K j), (if (L j i).1 = true then ‖hatSet B (z - (L j i).2.1)‖ ^ 2 else 0)) QM volume := by
      refine (continuous_const.sub (continuous_finsetSum Finset.univ fun i _ => ?_)).continuousOn.integrableOn_compact isCompact_Icc
      by_cases hi : (L j i).1 = true
      · simp only [hi, ↓reduceIte]
        exact (hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2
      · simp only [hi]; exact continuous_const
    have hStep_mono : ∫ z in QM, (V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) ≤
        ∫ z in QM, (V ^ 2 - ∑ i : Fin (K j), (if (L j i).1 = true then ‖hatSet B (z - (L j i).2.1)‖ ^ 2 else 0)) :=
      setIntegral_mono_on hInt_Λ hInt_Lj measurableSet_Icc fun z _ => by linarith [hsub_sum z]
    have hDCT : Tendsto (fun n : ℕ => ∫ z in QM,
        (V ^ 2 - ∑ i : Fin (K j), (if (encode (φ n) j i).1 = true then ‖hatSet B (z - (encode (φ n) j i).2.1)‖ ^ 2 else 0)))
        atTop (𝓝 (∫ z in QM, (V ^ 2 - ∑ i : Fin (K j), (if (L j i).1 = true then ‖hatSet B (z - (L j i).2.1)‖ ^ 2 else 0)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => V ^ 2) ?_
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_ ?_
      · intro n
        refine (continuous_const.sub (continuous_finsetSum Finset.univ fun i _ => ?_)).aestronglyMeasurable
        by_cases hi : (encode (φ n) j i).1 = true
        · simp only [hi, ↓reduceIte]
          exact (hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2
        · simp only [hi]; exact continuous_const
      · intro n
        refine Eventually.of_forall fun z => ?_
        rw [henc_sum (φ n) j z]
        have hF_ortho : ∀ u ∈ (E (φ n)).filter (fun u => u ∈ Box j),
            ∀ v ∈ (E (φ n)).filter (fun u => u ∈ Box j), u ≠ v → hatSet B (u - v) = 0 := fun u hu v hv huv =>
          hE_ortho (φ n) u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
        have hbes : ∑ u ∈ (E (φ n)).filter (fun u => u ∈ Box j), ‖hatSet B (z - u)‖ ^ 2 ≤ V ^ 2 :=
          bessel_finset_of_ortho hB_pos hB_fin ((E (φ n)).filter (fun u => u ∈ Box j)) hF_ortho z
        have hnn : 0 ≤ ∑ u ∈ (E (φ n)).filter (fun u => u ∈ Box j), ‖hatSet B (z - u)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_of_nonneg (by linarith)]
        linarith
      · refine Eventually.of_forall fun z => ?_
        refine tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun i _ => ?_)
        have hb := hlim_bool j i
        by_cases htr : (L j i).1 = true
        · simp only [htr, ↓reduceIte]
          have h1 : Tendsto (fun n => ‖hatSet B (z - (encode (φ n) j i).2.1)‖ ^ 2)
              atTop (𝓝 (‖hatSet B (z - (L j i).2.1)‖ ^ 2)) :=
            ((hcont_hat.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hlim_pt j i))).norm).pow 2
          exact h1.congr' (hb.mono fun n hn => by dsimp only; rw [hn, htr]; rfl)
        · rw [if_neg htr]
          exact tendsto_const_nhds.congr' (hb.mono fun n hn => by dsimp only; rw [hn, if_neg htr])
    have hTail_n : ∀ n : ℕ,
        ∫ z in QM, (∑ u ∈ (E (φ n)).filter (fun u => u ∉ Box j), ‖hatSet B (z - u)‖ ^ 2) ≤ ε / 2 := fun n => by
      let Fout := (E (φ n)).filter (fun u => u ∉ Box j)
      have hterm_eq : ∀ u ∈ Fout, ∫ z in QM, ‖hatSet B (z - u)‖ ^ 2 =
          ∫ y : Fin m → ℝ, ({y : Fin m → ℝ | y + u ∈ QM}).indicator (fun y => ‖hatSet B y‖ ^ 2) y := fun u _ => by
        rw [← integral_indicator measurableSet_Icc]
        have hmp := measurePreserving_add_right (volume : Measure (Fin m → ℝ)) u
        rw [← hmp.integral_comp (MeasurableEquiv.addRight u).measurableEmbedding]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        by_cases hy : y + u ∈ QM
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y : Fin m → ℝ | y + u ∈ QM} from hy),
            add_sub_cancel_right]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y : Fin m → ℝ | y + u ∈ QM} from hy)]
      have hint_term : ∀ u ∈ Fout, IntegrableOn (fun z : Fin m → ℝ => ‖hatSet B (z - u)‖ ^ 2) QM volume :=
        fun u _ => ((hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      have hint_ind : ∀ u ∈ Fout, Integrable (({y : Fin m → ℝ | y + u ∈ QM}).indicator (fun y => ‖hatSet B y‖ ^ 2)) volume :=
        fun u _ => (integrable_norm_sq_hatSet hBm hB_fin).indicator
          (measurableSet_Icc.preimage (continuous_id.add continuous_const).measurable)
      rw [integral_finsetSum Fout hint_term]
      have hsum_eq : ∑ u ∈ Fout, ∫ z in QM, ‖hatSet B (z - u)‖ ^ 2 =
          ∫ y : Fin m → ℝ, ∑ u ∈ Fout, ({y : Fin m → ℝ | y + u ∈ QM}).indicator (fun y => ‖hatSet B y‖ ^ 2) y := by
        rw [integral_finsetSum Fout hint_ind]
        exact Finset.sum_congr rfl hterm_eq
      rw [hsum_eq]
      have hpt : ∀ y : Fin m → ℝ,
          ∑ u ∈ Fout, ({y : Fin m → ℝ | y + u ∈ QM}).indicator (fun y => ‖hatSet B y‖ ^ 2) y ≤
            ({y : Fin m → ℝ | Ltail ≤ ‖y‖}).indicator
              (fun y => ((2 * (M : ℝ) + δ) / δ) ^ m * ‖hatSet B y‖ ^ 2) y := fun y => by
        by_cases hyL : Ltail ≤ ‖y‖
        · rw [Set.indicator_of_mem (show y ∈ {y : Fin m → ℝ | Ltail ≤ ‖y‖} from hyL)]
          let Fy := Fout.filter (fun u => y + u ∈ QM)
          have hFy_box : ∀ u ∈ Fy, ∀ i : Fin m, |u i - (-y) i| ≤ (M : ℝ) := fun u hu i => by
            have hyu := (Finset.mem_filter.mp hu).2
            have h1 := hyu.1 i; have h2 := hyu.2 i
            have heq : u i - (-y) i = (y + u) i := by simp [add_comm]
            rw [heq, abs_le]; exact ⟨h1, h2⟩
          have hFy_sep : ∀ u ∈ Fy, ∀ v ∈ Fy, u ≠ v → δ ≤ ‖u - v‖ := fun u hu v hv huv =>
            hsep_univ u v (hE_ortho (φ n) u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
              v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 huv)
          have hcard := card_box_le_of_sep hδ_pos (Nat.cast_nonneg M) hFy_sep hFy_box
          calc ∑ u ∈ Fout, ({y : Fin m → ℝ | y + u ∈ QM}).indicator (fun y => ‖hatSet B y‖ ^ 2) y
              = ∑ u ∈ Fout, (if y + u ∈ QM then ‖hatSet B y‖ ^ 2 else 0) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hyu : y + u ∈ QM
                · rw [Set.indicator_of_mem (show y ∈ {y : Fin m → ℝ | y + u ∈ QM} from hyu), if_pos hyu]
                · rw [Set.indicator_of_notMem (show y ∉ {y : Fin m → ℝ | y + u ∈ QM} from hyu), if_neg hyu]
            _ = ∑ u ∈ Fy, ‖hatSet B y‖ ^ 2 := (Finset.sum_filter _ _).symm
            _ = (Fy.card : ℝ) * ‖hatSet B y‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 * (M : ℝ) + δ) / δ) ^ m * ‖hatSet B y‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        · rw [Set.indicator_of_notMem (show y ∉ {y : Fin m → ℝ | Ltail ≤ ‖y‖} from hyL)]
          refine le_of_eq (Finset.sum_eq_zero fun u hu => ?_)
          have hnot_yu : y + u ∉ QM := by
            intro hyu
            have hu_out : ¬ (∀ i : Fin m, |u i| ≤ (j : ℝ) + 1) := fun hb =>
              (Finset.mem_filter.mp hu).2 ((hBox_mem j u).mpr hb)
            push Not at hu_out
            obtain ⟨i₀, hi₀⟩ := hu_out
            have hq : |(y + u) i₀| ≤ (M : ℝ) := abs_le.mpr ⟨hyu.1 i₀, hyu.2 i₀⟩
            have htri : |u i₀| - |(y + u) i₀| ≤ |y i₀| := by
              have h1 := abs_sub_abs_le_abs_sub (u i₀) ((y + u) i₀)
              have h2 : u i₀ - (y + u) i₀ = -y i₀ := by simp
              rw [h2, abs_neg] at h1; exact h1
            have hyi : Ltail ≤ |y i₀| := by linarith
            have hy_ge : Ltail ≤ ‖y‖ := le_trans hyi (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i₀)
            exact hyL hy_ge
          simp [hnot_yu]
      have hint_rhs : Integrable (({y : Fin m → ℝ | Ltail ≤ ‖y‖}).indicator
          (fun y => ((2 * (M : ℝ) + δ) / δ) ^ m * ‖hatSet B y‖ ^ 2)) volume :=
        ((integrable_norm_sq_hatSet hBm hB_fin).const_mul _).indicator
          (isClosed_le continuous_const continuous_norm).measurableSet
      calc ∫ y : Fin m → ℝ, ∑ u ∈ Fout, ({y : Fin m → ℝ | y + u ∈ QM}).indicator (fun y => ‖hatSet B y‖ ^ 2) y
          ≤ ∫ y : Fin m → ℝ, ({y : Fin m → ℝ | Ltail ≤ ‖y‖}).indicator
              (fun y => ((2 * (M : ℝ) + δ) / δ) ^ m * ‖hatSet B y‖ ^ 2) y :=
            integral_mono (integrable_finsetSum Fout hint_ind) hint_rhs hpt
        _ = ((2 * (M : ℝ) + δ) / δ) ^ m * ∫ y in {y : Fin m → ℝ | Ltail ≤ ‖y‖}, ‖hatSet B y‖ ^ 2 := by
            rw [integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet,
              integral_const_mul]
        _ ≤ ((2 * (M : ℝ) + δ) / δ) ^ m * η := by
            refine mul_le_mul_of_nonneg_left ?_ hCpack_pos.le
            have h1 : ENNReal.ofReal (∫ y in {y : Fin m → ℝ | Ltail ≤ ‖y‖}, ‖hatSet B y‖ ^ 2) =
                ∫⁻ y in {y : Fin m → ℝ | Ltail ≤ ‖y‖}, ENNReal.ofReal (‖hatSet B y‖ ^ 2) :=
              ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_hatSet hBm hB_fin).integrableOn
                (Eventually.of_forall fun _ => sq_nonneg _)
            rw [← h1] at htail_enn
            exact (ENNReal.ofReal_le_ofReal_iff hη_pos.le).mp htail_enn
        _ = ε / 2 := by dsimp only [η]; field_simp [hCpack_pos.ne']
    have hEv_n : ∀ᶠ n : ℕ in atTop,
        ∫ z in QM, (V ^ 2 - ∑ i : Fin (K j), (if (encode (φ n) j i).1 = true then ‖hatSet B (z - (encode (φ n) j i).2.1)‖ ^ 2 else 0)) ≤ ε := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
      refine (eventually_ge_atTop (max M N₀)).mono fun n hn => ?_
      have hφ_ge_n : n ≤ φ n := hφ_mono.id_le n
      have hM_le : (M : ℝ) ≤ (φ n : ℝ) + 1 := by
        have : M ≤ φ n := le_trans (le_trans (le_max_left M N₀) hn) hφ_ge_n
        have : (M : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast this
        linarith
      have hQM_sub : QM ⊆ Set.Icc (fun _ : Fin m => -((φ n : ℝ) + 1)) (fun _ : Fin m => ((φ n : ℝ) + 1)) :=
        fun z hz => ⟨fun i => by linarith [hz.1 i], fun i => by linarith [hz.2 i]⟩
      have hdef_QM : ∫ z in QM, (V ^ 2 - ∑ u ∈ E (φ n), ‖hatSet B (z - u)‖ ^ 2) ≤ 1 / ((φ n : ℝ) + 1) := by
        have hcont_fn : Continuous (fun z : Fin m → ℝ => V ^ 2 - ∑ u ∈ E (φ n), ‖hatSet B (z - u)‖ ^ 2) :=
          continuous_const.sub (continuous_finsetSum (E (φ n)) fun u _ =>
            (hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2)
        have hnn_fn : ∀ z, 0 ≤ V ^ 2 - ∑ u ∈ E (φ n), ‖hatSet B (z - u)‖ ^ 2 := fun z =>
          sub_nonneg.mpr (bessel_finset_of_ortho hB_pos hB_fin (E (φ n)) (hE_ortho (φ n)) z)
        exact le_trans (setIntegral_mono_set (hcont_fn.continuousOn.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall hnn_fn) hQM_sub.eventuallyLE) (hE_def (φ n))
      have hsplit_pt : ∀ z : Fin m → ℝ,
          V ^ 2 - ∑ i : Fin (K j), (if (encode (φ n) j i).1 = true then ‖hatSet B (z - (encode (φ n) j i).2.1)‖ ^ 2 else 0) =
            (V ^ 2 - ∑ u ∈ E (φ n), ‖hatSet B (z - u)‖ ^ 2) +
            ∑ u ∈ (E (φ n)).filter (fun u => u ∉ Box j), ‖hatSet B (z - u)‖ ^ 2 := fun z => by
        rw [henc_sum (φ n) j z]
        have hpart := (Finset.sum_filter_add_sum_filter_not (E (φ n)) (fun u => u ∈ Box j)
          (fun u => ‖hatSet B (z - u)‖ ^ 2)).symm
        linarith
      simp_rw [hsplit_pt]
      have hint1 : IntegrableOn (fun z : Fin m → ℝ => V ^ 2 - ∑ u ∈ E (φ n), ‖hatSet B (z - u)‖ ^ 2) QM volume :=
        (continuous_const.sub (continuous_finsetSum (E (φ n)) fun u _ =>
          (hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
      have hint2 : IntegrableOn (fun z : Fin m → ℝ =>
          ∑ u ∈ (E (φ n)).filter (fun u => u ∉ Box j), ‖hatSet B (z - u)‖ ^ 2) QM volume :=
        (continuous_finsetSum _ fun u _ =>
          (hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      rw [integral_add hint1 hint2]
      have hinv_le : 1 / ((φ n : ℝ) + 1) ≤ ε / 2 := by
        have h1 : 2 / ε < (φ n : ℝ) + 1 := by
          have : N₀ ≤ φ n := le_trans (le_trans (le_max_right M N₀) hn) hφ_ge_n
          have : (N₀ : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast this
          linarith
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have h2 := (div_lt_iff₀ hε).mp h1
        linarith
      linarith [hdef_QM, hinv_le, hTail_n n]
    exact le_trans hStep_mono (le_of_tendsto hDCT hEv_n)
  have hae_parseval : ∀ᵐ z : Fin m → ℝ ∂volume, ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 = V ^ 2 := by
    have hbox_ae : ∀ M : ℕ, ∀ᵐ z : Fin m → ℝ ∂volume.restrict
        (Set.Icc (fun _ : Fin m => -((M : ℝ) + 1)) (fun _ : Fin m => ((M : ℝ) + 1))),
        V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 = 0 := fun M => by
      let QM := Set.Icc (fun _ : Fin m => -((M : ℝ) + 1)) (fun _ : Fin m => ((M : ℝ) + 1))
      have hInt : Integrable (fun z : Fin m → ℝ => V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) (volume.restrict QM) := by
        refine (integrableOn_const (C := V ^ 2) isCompact_Icc.measure_lt_top.ne).mono'
          (measurable_const.sub hsum_meas).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        have h1 : ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 ≤ V ^ 2 :=
          (bessel_tsum_of_ortho hB_pos hB_fin hΛ_ortho z).2
        have h2 : 0 ≤ ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
        rw [Real.norm_of_nonneg (by linarith)]; linarith
      have hnn : 0 ≤ᵐ[volume.restrict QM] fun z : Fin m → ℝ => V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 :=
        Eventually.of_forall fun z => sub_nonneg.mpr (bessel_tsum_of_ortho hB_pos hB_fin hΛ_ortho z).2
      have hle0 : ∫ z in QM, (V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) ≤ 0 := by
        simpa [QM, Nat.cast_add, Nat.cast_one] using hae_box (M + 1) (Nat.succ_pos M)
      have heq0 : ∫ z in QM, (V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2) = 0 :=
        le_antisymm hle0 (integral_nonneg_of_ae hnn)
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hInt).mp heq0
    have hall_M : ∀ᵐ z : Fin m → ℝ ∂volume, ∀ M : ℕ,
        z ∈ Set.Icc (fun _ : Fin m => -((M : ℝ) + 1)) (fun _ : Fin m => ((M : ℝ) + 1)) →
        V ^ 2 - ∑' u : Λ, ‖hatSet B (z - u.1)‖ ^ 2 = 0 :=
      ae_all_iff.mpr fun M => (ae_restrict_iff' measurableSet_Icc).mp (hbox_ae M)
    filter_upwards [hall_M] with z hz
    obtain ⟨M, hM⟩ := exists_nat_ge ‖z‖
    have hmem : z ∈ Set.Icc (fun _ : Fin m => -((M : ℝ) + 1)) (fun _ : Fin m => ((M : ℝ) + 1)) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h1 := (abs_le.mp (le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) hM)).1
        linarith
      · have h2 := (abs_le.mp (le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) hM)).2
        linarith
    linarith [hz M hmem]
  exact ⟨Λ, spectralPair_of_ae_parseval hBm hB_pos hB_fin hΛ_ortho hae_parseval⟩

end SpectralR2H1

theorem OMA.solution : OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2.H1 :=
  fun m hm B hBbd hBm hBreal hdens =>
    SpectralR2H1.r2_h1_main m hm B hBbd hBm hBreal hdens
