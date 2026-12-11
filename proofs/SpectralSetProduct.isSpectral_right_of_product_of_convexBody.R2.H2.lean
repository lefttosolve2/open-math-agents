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

namespace SpectralR2H2

lemma volume_productSet_eq {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    volume {x : Fin (n + m) → ℝ |
        (fun i : Fin n => x (Fin.castAdd m i)) ∈ A ∧
        (fun j : Fin m => x (Fin.natAdd n j)) ∈ B} =
      volume A * volume B := by
  let e1 : (Fin n ⊕ Fin m → ℝ) ≃ᵐ (Fin (n + m) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => ℝ) finSumFinEquiv
  let e2 : (Fin n ⊕ Fin m → ℝ) ≃ᵐ ((Fin n → ℝ) × (Fin m → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)
  let e : (Fin (n + m) → ℝ) ≃ᵐ ((Fin n → ℝ) × (Fin m → ℝ)) := e1.symm.trans e2
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + m) => ℝ) finSumFinEquiv).symm
  have hpre : e ⁻¹' (A ×ˢ B) =
      {x : Fin (n + m) → ℝ |
        (fun i : Fin n => x (Fin.castAdd m i)) ∈ A ∧
        (fun j : Fin m => x (Fin.natAdd n j)) ∈ B} := by
    ext x
    have h1 : ∀ i : Fin n, e1.symm x (Sum.inl i) = x (Fin.castAdd m i) := fun i => by
      simp [e1, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply, finSumFinEquiv_apply_left]
    have h2 : ∀ j : Fin m, e1.symm x (Sum.inr j) = x (Fin.natAdd n j) := fun j => by
      simp [e1, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply, finSumFinEquiv_apply_right]
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, e, e2,
      MeasurableEquiv.trans_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
      Equiv.sumPiEquivProdPi, Equiv.coe_fn_mk, h1, h2]
  rw [← hpre, hmp.measure_preimage (hAm.prod hBm).nullMeasurableSet, Measure.prod_prod]

lemma landau_lower_density {d : ℕ} (hd : 0 < d) {Ω Λ : Set (Fin d → ℝ)}
    (hΩm : MeasurableSet Ω) (hsp : spectralPair Ω Λ) :
    ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ R : ℕ, T ≤ R → ∃ J : Finset (Fin d → ℝ),
      (∀ u ∈ J, u ∈ Λ ∧ ∀ i : Fin d, |u i| ≤ (R : ℝ) / 2) ∧
      (k : ℝ) * volume.real Ω * (R : ℝ) ^ d ≤ ((k : ℝ) + 1) * (J.card : ℝ) := by
  classical
  rcases hsp with ⟨hΩ_nm, hΩ_pos, hΩ_fin, hortho_ip, hdense⟩
  have hsp' : spectralPair Ω Λ := ⟨hΩ_nm, hΩ_pos, hΩ_fin, hortho_ip, hdense⟩
  let V : ℝ := volume.real Ω
  have hV_pos : 0 < V := ENNReal.toReal_pos hΩ_pos.ne' hΩ_fin
  have hΩ_vol : volume Ω = ENNReal.ofReal V := (ENNReal.ofReal_toReal hΩ_fin).symm
  have hortho_hat : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v → hatSet Ω (v - u) = 0 := fun u hu v hv huv => by
    have h1 := hortho_ip v hv u hu huv.symm
    rwa [inner_expChar_eq_hatSet hΩ_fin v u] at h1
  obtain ⟨δ, hδ_pos, hsep⟩ := separation_of_ortho hΩ_pos hΩ_fin hortho_hat
  have hΛ_cnt : Λ.Countable := countable_of_sep hδ_pos hsep
  have : Countable Λ := hΛ_cnt.to_subtype
  have hpl : ∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal (‖hatSet Ω ξ‖ ^ 2) = ENNReal.ofReal V := by
    rw [plancherel_hatSet hΩm hΩ_fin, hΩ_vol]
  intro k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hCpack_pos : 0 < (2 / δ) ^ d := pow_pos (div_pos two_pos hδ_pos) d
  let η : ℝ := V ^ 2 / (4 * ((k : ℝ) + 1) * (2 / δ) ^ d)
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos hV_pos) (by positivity)
  obtain ⟨L, hL_pos, htail⟩ := hatSet_tail_small hΩm hΩ_fin hη_pos
  obtain ⟨T1, hT1⟩ := exists_nat_ge δ
  obtain ⟨T2, hT2⟩ := exists_nat_gt (4 * (d : ℝ) * L * ((k : ℝ) + 1))
  let T : ℕ := max T1 (max T2 1)
  refine ⟨T, fun R hRT => ?_⟩
  have hR_ge_δ : δ ≤ (R : ℝ) := le_trans hT1 (by exact_mod_cast (le_trans (le_max_left _ _) hRT))
  have hR_gt_big : 4 * (d : ℝ) * L * ((k : ℝ) + 1) < (R : ℝ) :=
    lt_of_lt_of_le hT2 (by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRT))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 1 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hRT
    exact_mod_cast (show 0 < R by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdk_ge1 : (1 : ℝ) ≤ (d : ℝ) * ((k : ℝ) + 1) := by nlinarith
  have h2L_lt_R : 2 * L < (R : ℝ) := by nlinarith
  have hJ_fin : (Λ ∩ {u : Fin d → ℝ | ∀ i : Fin d, |u i - (0 : Fin d → ℝ) i| ≤ (R : ℝ) / 2}).Finite :=
    finite_inter_box_of_sep hδ_pos hsep 0 (by positivity)
  let J : Finset (Fin d → ℝ) := hJ_fin.toFinset
  have hJ_mem : ∀ u : Fin d → ℝ, u ∈ J ↔ u ∈ Λ ∧ ∀ i : Fin d, |u i| ≤ (R : ℝ) / 2 := fun u => by
    simp [J, Set.Finite.mem_toFinset]
  refine ⟨J, fun u hu => (hJ_mem u).mp hu, ?_⟩
  let rIn : ℝ := (R : ℝ) / 2 - L
  have hrIn_pos : 0 < rIn := by dsimp only [rIn]; linarith
  let Q_in : Set (Fin d → ℝ) := Set.Icc (fun _ : Fin d => -rIn) (fun _ : Fin d => rIn)
  have hQ_meas : MeasurableSet Q_in := measurableSet_Icc
  have hQ_mem : ∀ x : Fin d → ℝ, x ∈ Q_in ↔ ∀ i : Fin d, |x i| ≤ rIn := fun x => by
    simp only [Q_in, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have hQ_vol : volume Q_in = ENNReal.ofReal (((R : ℝ) - 2 * L) ^ d) := by
    dsimp only [Q_in]
    rw [volume_Icc_pi_eq]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ rIn - (-rIn))]
    congr 2; dsimp only [rIn]; ring
  have hcont_hat := continuous_hatSet hΩ_fin
  have hmeas_term : ∀ u : Λ, Measurable (fun x : Fin d → ℝ => ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2)) := fun u =>
    ENNReal.continuous_ofReal.measurable.comp
      (((hcont_hat.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable)
  have hLHS_eq : ∫⁻ x in Q_in, (∑' u : Λ, ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2)) =
      ENNReal.ofReal (V ^ 2 * ((R : ℝ) - 2 * L) ^ d) := by
    simp_rw [parseval_of_spectralPair hsp']
    rw [setLIntegral_const, hQ_vol, ← ENNReal.ofReal_mul (sq_nonneg V)]
  have hSwap : ∫⁻ x in Q_in, (∑' u : Λ, ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2)) =
      ∑' u : Λ, ∫⁻ x in Q_in, ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2) :=
    lintegral_tsum fun u => (hmeas_term u).aemeasurable
  let fTerm : Λ → ℝ≥0∞ := fun u => ∫⁻ x in Q_in, ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2)
  have hSplit : ∑' u : Λ, fTerm u =
      (∑' u : Λ, if u.1 ∈ J then fTerm u else 0) + (∑' u : Λ, if u.1 ∉ J then fTerm u else 0) := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    by_cases hu : u.1 ∈ J <;> simp [hu]
  have hInside : (∑' u : Λ, if u.1 ∈ J then fTerm u else 0) ≤ ENNReal.ofReal ((J.card : ℝ) * V) := by
    let fJ : {x // x ∈ J} ↪ Λ :=
      ⟨fun u => ⟨u.1, ((hJ_mem u.1).mp u.2).1⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
    let Jsub : Finset Λ := J.attach.map fJ
    have hJsub_card : Jsub.card = J.card := by simp [Jsub]
    have hsupp : ∀ u : Λ, u ∉ Jsub → (if u.1 ∈ J then fTerm u else 0) = 0 := fun u hu => by
      have hnot : u.1 ∉ J := by
        intro hmem
        apply hu
        exact Finset.mem_map.mpr ⟨⟨u.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      simp [hnot]
    rw [tsum_eq_sum hsupp]
    calc ∑ u ∈ Jsub, (if u.1 ∈ J then fTerm u else 0)
        ≤ ∑ u ∈ Jsub, ENNReal.ofReal V := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs
          · dsimp only [fTerm]
            calc ∫⁻ x in Q_in, ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2)
                ≤ ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (‖hatSet Ω (x - u.1)‖ ^ 2) :=
                  setLIntegral_le_lintegral Q_in _
              _ = ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) :=
                  (measurePreserving_sub_right volume u.1).lintegral_comp_emb
                    (MeasurableEquiv.subRight u.1).measurableEmbedding
                    (fun y => ENNReal.ofReal (‖hatSet Ω y‖ ^ 2))
              _ = ENNReal.ofReal V := hpl
          · exact bot_le
      _ = (J.card : ℝ≥0∞) * ENNReal.ofReal V := by
          rw [Finset.sum_const, nsmul_eq_mul, hJsub_card]
      _ = ENNReal.ofReal ((J.card : ℝ) * V) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hTail : (∑' u : Λ, if u.1 ∉ J then fTerm u else 0) ≤
      ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d * η) := by
    let termY : Λ → (Fin d → ℝ) → ℝ≥0∞ := fun u y =>
      if u.1 ∉ J ∧ y + u.1 ∈ Q_in then ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) else 0
    have hterm_eq : ∀ u : Λ, (if u.1 ∉ J then fTerm u else 0) = ∫⁻ y : Fin d → ℝ, termY u y := fun u => by
      by_cases hu : u.1 ∈ J
      · simp [hu, termY]
      · simp only [hu, not_false_eq_true, ↓reduceIte, fTerm]
        rw [← lintegral_indicator hQ_meas]
        have hmp_add : MeasurePreserving (fun y : Fin d → ℝ => y + u.1) volume volume :=
          measurePreserving_add_right volume u.1
        rw [← hmp_add.lintegral_comp_emb (MeasurableEquiv.addRight u.1).measurableEmbedding]
        refine lintegral_congr fun y => ?_
        dsimp only [termY]
        by_cases hy : y + u.1 ∈ Q_in
        · simp [hu, hy, add_sub_cancel_right]
        · simp [hy]
    have hmeas_termY : ∀ u : Λ, Measurable (termY u) := fun u => by
      dsimp only [termY]
      by_cases hu : u.1 ∉ J
      · simp only [hu, true_and, not_false_eq_true]
        have hS : MeasurableSet {y : Fin d → ℝ | y + u.1 ∈ Q_in} :=
          hQ_meas.preimage (continuous_id.add continuous_const).measurable
        have hfn : (fun y : Fin d → ℝ => if y + u.1 ∈ Q_in then ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) else 0) =
            ({y : Fin d → ℝ | y + u.1 ∈ Q_in}).indicator (fun y => ENNReal.ofReal (‖hatSet Ω y‖ ^ 2)) := by
          ext y; by_cases hy : y + u.1 ∈ Q_in <;> simp [hy]
        rw [hfn]
        exact (ENNReal.continuous_ofReal.measurable.comp ((hcont_hat.norm.pow 2).measurable)).indicator hS
      · simp only [hu, false_and, ↓reduceIte]; exact measurable_const
    simp_rw [hterm_eq]
    rw [← lintegral_tsum fun u => (hmeas_termY u).aemeasurable]
    have hpt_bound : ∀ y : Fin d → ℝ,
        ∑' u : Λ, termY u y ≤
          ({y : Fin d → ℝ | L ≤ ‖y‖}).indicator
            (fun y => ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d) * ENNReal.ofReal (‖hatSet Ω y‖ ^ 2)) y := by
      intro y
      by_cases hyL : L ≤ ‖y‖
      · rw [Set.indicator_of_mem (show y ∈ {y : Fin d → ℝ | L ≤ ‖y‖} from hyL)]
        have hFy_fin : (Λ ∩ {u : Fin d → ℝ | ∀ i : Fin d, |u i - (-y) i| ≤ (R : ℝ) / 2}).Finite :=
          finite_inter_box_of_sep hδ_pos hsep (-y) (by positivity)
        let Fy : Finset (Fin d → ℝ) := hFy_fin.toFinset
        let fFy : {x // x ∈ Fy} ↪ Λ :=
          ⟨fun u => ⟨u.1, (hFy_fin.mem_toFinset.mp u.2).1⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
        let FySub : Finset Λ := Fy.attach.map fFy
        have hFySub_card : FySub.card = Fy.card := by simp [FySub]
        have hsupp_y : ∀ u : Λ, u ∉ FySub → termY u y = 0 := fun u hu => by
          dsimp only [termY]
          split_ifs with hcond
          · exfalso
            apply hu
            have hbox : ∀ i : Fin d, |u.1 i - (-y) i| ≤ (R : ℝ) / 2 := fun i => by
              have h1 := (hQ_mem (y + u.1)).mp hcond.2 i
              have h2 : u.1 i - (-y) i = (y + u.1) i := by simp [add_comm]
              rw [h2]; dsimp only [rIn] at h1; linarith
            have hu_in : u.1 ∈ Fy := hFy_fin.mem_toFinset.mpr ⟨u.2, hbox⟩
            exact Finset.mem_map.mpr ⟨⟨u.1, hu_in⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
          · rfl
        rw [tsum_eq_sum hsupp_y]
        have hcard_bound : (Fy.card : ℝ) ≤ (2 / δ) ^ d * (R : ℝ) ^ d := by
          have h1 := card_box_le_of_sep hδ_pos (by positivity : 0 ≤ (R : ℝ) / 2)
            (fun u hu v hv huv => hsep u (hFy_fin.mem_toFinset.mp hu).1 v (hFy_fin.mem_toFinset.mp hv).1 huv)
            (fun u hu => (hFy_fin.mem_toFinset.mp hu).2)
          calc (Fy.card : ℝ) ≤ ((2 * ((R : ℝ) / 2) + δ) / δ) ^ d := h1
            _ ≤ ((2 * (R : ℝ)) / δ) ^ d := by
              refine pow_le_pow_left₀ (div_nonneg (by linarith) hδ_pos.le) ?_ d
              exact div_le_div_of_nonneg_right (by linarith) hδ_pos.le
            _ = (2 / δ) ^ d * (R : ℝ) ^ d := by rw [mul_div_right_comm, mul_pow]
        calc ∑ u ∈ FySub, termY u y
            ≤ ∑ _u ∈ FySub, ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) := by
              refine Finset.sum_le_sum fun u _ => ?_
              dsimp only [termY]; split_ifs <;> simp
          _ = (Fy.card : ℝ≥0∞) * ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hFySub_card]
          _ ≤ ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d) * ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              rw [← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal hcard_bound
      · rw [Set.indicator_of_notMem (show y ∉ {y : Fin d → ℝ | L ≤ ‖y‖} from hyL)]
        have hzero : ∀ u : Λ, termY u y = 0 := fun u => by
          dsimp only [termY]
          split_ifs with hcond
          · exfalso
            have hnot_box : ¬ (∀ i : Fin d, |u.1 i| ≤ (R : ℝ) / 2) := fun hb =>
              hcond.1 ((hJ_mem u.1).mpr ⟨u.2, hb⟩)
            push Not at hnot_box
            obtain ⟨i₀, hi₀⟩ := hnot_box
            have hq := (hQ_mem (y + u.1)).mp hcond.2 i₀
            have htri : |u.1 i₀| - |(y + u.1) i₀| ≤ |y i₀| := by
              have h1 := abs_sub_abs_le_abs_sub (u.1 i₀) ((y + u.1) i₀)
              have h2 : u.1 i₀ - (y + u.1) i₀ = -y i₀ := by simp
              rw [h2, abs_neg] at h1
              exact h1
            have hyi : L ≤ |y i₀| := by dsimp only [rIn] at hq; linarith
            have hy_ge : L ≤ ‖y‖ := le_trans hyi (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i₀)
            exact hyL hy_ge
          · rfl
        simp [hzero]
    calc ∫⁻ y : Fin d → ℝ, ∑' u : Λ, termY u y
        ≤ ∫⁻ y : Fin d → ℝ, ({y : Fin d → ℝ | L ≤ ‖y‖}).indicator
            (fun y => ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d) * ENNReal.ofReal (‖hatSet Ω y‖ ^ 2)) y :=
          lintegral_mono hpt_bound
      _ = ∫⁻ y in {y : Fin d → ℝ | L ≤ ‖y‖},
            ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d) * ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) :=
          lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet _
      _ = ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d) *
            ∫⁻ y in {y : Fin d → ℝ | L ≤ ‖y‖}, ENNReal.ofReal (‖hatSet Ω y‖ ^ 2) :=
          lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp (hcont_hat.norm.pow 2).measurable)
      _ ≤ ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d) * ENNReal.ofReal η := by gcongr
      _ = ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d * η) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hComb_enn : ENNReal.ofReal (V ^ 2 * ((R : ℝ) - 2 * L) ^ d) ≤
      ENNReal.ofReal ((J.card : ℝ) * V + (2 / δ) ^ d * (R : ℝ) ^ d * η) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ENNReal.ofReal (V ^ 2 * ((R : ℝ) - 2 * L) ^ d)
        = ∑' u : Λ, fTerm u := hLHS_eq.symm.trans hSwap
      _ = (∑' u : Λ, if u.1 ∈ J then fTerm u else 0) + (∑' u : Λ, if u.1 ∉ J then fTerm u else 0) := hSplit
      _ ≤ ENNReal.ofReal ((J.card : ℝ) * V) + ENNReal.ofReal ((2 / δ) ^ d * (R : ℝ) ^ d * η) :=
          add_le_add hInside hTail
  have hComb : V ^ 2 * ((R : ℝ) - 2 * L) ^ d ≤ (J.card : ℝ) * V + (2 / δ) ^ d * (R : ℝ) ^ d * η :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hComb_enn
  have hTail_simp : (2 / δ) ^ d * (R : ℝ) ^ d * η = V ^ 2 / (4 * ((k : ℝ) + 1)) * (R : ℝ) ^ d := by
    dsimp only [η]
    field_simp [hCpack_pos.ne', hk1_pos.ne']
  rw [hTail_simp] at hComb
  have hBern : (1 - 1 / (2 * ((k : ℝ) + 1))) * (R : ℝ) ^ d ≤ ((R : ℝ) - 2 * L) ^ d := by
    have hx0 : 0 ≤ 2 * L / (R : ℝ) := by positivity
    have hx1 : 2 * L / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr h2L_lt_R.le
    have h1 := bernoulli_sub_le d hx0 hx1
    have hdx : (d : ℝ) * (2 * L / (R : ℝ)) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hR_pos (by positivity)]
      nlinarith
    have h2 : 1 - 1 / (2 * ((k : ℝ) + 1)) ≤ (1 - 2 * L / (R : ℝ)) ^ d := le_trans (by linarith) h1
    have h3 : (1 - 2 * L / (R : ℝ)) ^ d * (R : ℝ) ^ d = ((R : ℝ) - 2 * L) ^ d := by
      rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ hR_pos.ne']
    rw [← h3]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hR_pos.le d)
  have hStep1 : V ^ 2 * ((1 - 1 / (2 * ((k : ℝ) + 1))) * (R : ℝ) ^ d) ≤
      (J.card : ℝ) * V + V ^ 2 / (4 * ((k : ℝ) + 1)) * (R : ℝ) ^ d :=
    le_trans (mul_le_mul_of_nonneg_left hBern (sq_nonneg V)) hComb
  have hStep2 : (k : ℝ) / ((k : ℝ) + 1) * V ^ 2 * (R : ℝ) ^ d ≤ (J.card : ℝ) * V := by
    have hcoeff : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) - 1 / (4 * ((k : ℝ) + 1)) := by
      have heq : (1 : ℝ) - 1 / (2 * ((k : ℝ) + 1)) - 1 / (4 * ((k : ℝ) + 1)) - (k : ℝ) / ((k : ℝ) + 1) =
          1 / (4 * ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']; ring
      have hpos : (0 : ℝ) < 1 / (4 * ((k : ℝ) + 1)) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg V) (pow_nonneg hR_pos.le d))
    have hlin : (1 - 1 / (2 * ((k : ℝ) + 1)) - 1 / (4 * ((k : ℝ) + 1))) * (V ^ 2 * (R : ℝ) ^ d) ≤
        (J.card : ℝ) * V := by
      have heq : (1 - 1 / (2 * ((k : ℝ) + 1)) - 1 / (4 * ((k : ℝ) + 1))) * (V ^ 2 * (R : ℝ) ^ d) =
          V ^ 2 * ((1 - 1 / (2 * ((k : ℝ) + 1))) * (R : ℝ) ^ d) - V ^ 2 / (4 * ((k : ℝ) + 1)) * (R : ℝ) ^ d := by ring
      linarith [hStep1, heq]
    calc (k : ℝ) / ((k : ℝ) + 1) * V ^ 2 * (R : ℝ) ^ d
        = (k : ℝ) / ((k : ℝ) + 1) * (V ^ 2 * (R : ℝ) ^ d) := by ring
      _ ≤ (1 - 1 / (2 * ((k : ℝ) + 1)) - 1 / (4 * ((k : ℝ) + 1))) * (V ^ 2 * (R : ℝ) ^ d) := hmul
      _ ≤ (J.card : ℝ) * V := hlin
  have hFinal : (k : ℝ) * V * (R : ℝ) ^ d ≤ ((k : ℝ) + 1) * (J.card : ℝ) := by
    have h1 : (k : ℝ) * V ^ 2 * (R : ℝ) ^ d ≤ ((k : ℝ) + 1) * ((J.card : ℝ) * V) := by
      have hmul := mul_le_mul_of_nonneg_left hStep2 hk1_pos.le
      have hcancel : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) * V ^ 2 * (R : ℝ) ^ d) =
          (k : ℝ) * V ^ 2 * (R : ℝ) ^ d := by
        field_simp [hk1_pos.ne']
      linarith
    nlinarith
  exact hFinal

theorem r2_h2_main (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (hAint : (interior (A : Set (Fin n → ℝ))).Nonempty)
    (_hBbd : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (Λ : Set (Fin (n + m) → ℝ))
    (hsp : spectralPair
      {x : Fin (n + m) → ℝ |
        (fun i : Fin n => x (Fin.castAdd m i)) ∈ (A : Set (Fin n → ℝ)) ∧
        (fun j : Fin m => x (Fin.natAdd n j)) ∈ B} Λ) :
    0 < volume.real (A : Set (Fin n → ℝ)) ∧ 0 < volume.real B ∧
    ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ R : ℕ, T ≤ R → ∃ J : Finset (Fin (n + m) → ℝ),
      (∀ u ∈ J, u ∈ Λ ∧ ∀ i : Fin (n + m), |u i| ≤ (R : ℝ) / 2) ∧
      (k : ℝ) * volume.real (A : Set (Fin n → ℝ)) * volume.real B * (R : ℝ) ^ (n + m) ≤
        ((k : ℝ) + 1) * (J.card : ℝ) := by
  let Ω : Set (Fin (n + m) → ℝ) :=
    {x | (fun i : Fin n => x (Fin.castAdd m i)) ∈ (A : Set (Fin n → ℝ)) ∧
      (fun j : Fin m => x (Fin.natAdd n j)) ∈ B}
  have hAm : MeasurableSet (A : Set (Fin n → ℝ)) := A.isCompact.isClosed.measurableSet
  have hΩm : MeasurableSet Ω :=
    (hAm.preimage (continuous_pi fun i => continuous_apply (Fin.castAdd m i)).measurable).inter
      (hBm.preimage (continuous_pi fun j => continuous_apply (Fin.natAdd n j)).measurable)
  have hvol_prod : volume Ω = volume (A : Set (Fin n → ℝ)) * volume B :=
    volume_productSet_eq (A : Set (Fin n → ℝ)) B hAm hBm
  have hA_pos_enn : 0 < volume (A : Set (Fin n → ℝ)) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hAint) (measure_mono interior_subset)
  have hA_fin : volume (A : Set (Fin n → ℝ)) ≠ ⊤ := A.isCompact.measure_lt_top.ne
  have hA_pos : 0 < volume.real (A : Set (Fin n → ℝ)) := ENNReal.toReal_pos hA_pos_enn.ne' hA_fin
  rcases hsp with ⟨hΩ_nm, hΩ_pos, hΩ_fin, hortho, hdense⟩
  have hB_pos_enn : 0 < volume B := by
    by_contra h0
    have hBeq : volume B = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hvol_prod, hBeq, mul_zero] at hΩ_pos
    exact lt_irrefl 0 hΩ_pos
  have hB_fin : volume B ≠ ⊤ := by
    intro htop
    rw [hvol_prod, htop, ENNReal.mul_top hA_pos_enn.ne'] at hΩ_fin
    exact hΩ_fin rfl
  have hB_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos_enn.ne' hB_fin
  have hvol_real : volume.real Ω = volume.real (A : Set (Fin n → ℝ)) * volume.real B := by
    simp only [Measure.real, hvol_prod, ENNReal.toReal_mul]
  refine ⟨hA_pos, hB_pos, ?_⟩
  have hlandau := landau_lower_density (by omega : 0 < n + m) hΩm
    ⟨hΩ_nm, hΩ_pos, hΩ_fin, hortho, hdense⟩
  intro k hk
  obtain ⟨T, hT⟩ := hlandau k hk
  refine ⟨T, fun R hR => ?_⟩
  obtain ⟨J, hJ1, hJ2⟩ := hT R hR
  refine ⟨J, hJ1, ?_⟩
  rw [hvol_real] at hJ2
  linarith

end SpectralR2H2

theorem OMA.solution : OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2.H2 :=
  fun n m hn hm A B hAint hBbd hBm Λ hsp =>
    SpectralR2H2.r2_h2_main n m hn hm A B hAint hBbd hBm Λ hsp
