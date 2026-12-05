import OMAStatements.S_arxiv_2606_12607

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
open OMA.S_arxiv_2606_12607

noncomputable section

namespace AdaptiveCompatibility

private theorem ae_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Linfty μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with x hx
  rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at hx
  simpa using ENNReal.toReal_mono (by simp) hx

private theorem norm_le_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : Linfty μ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  simpa using Lp.norm_le_of_ae_bound hC hf

private theorem ae_sub_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Linfty μ) : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ ‖f - g‖ := by
  filter_upwards [ae_norm_le (f - g), Lp.coeFn_sub f g] with x h₁ h₂
  simpa only [h₂, Pi.sub_apply] using h₁

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private theorem fastField_bound (H : ℝ × ℝ → ℝ) (hH : Continuous H) (M : ℝ)
    (hM : ∀ z, ‖H z‖ ≤ M) (θ : Linfty μ) :
    ‖fastField H hH M hM θ‖ ≤ M := by
  apply norm_le_ae ((norm_nonneg _).trans (hM (0, 0)))
  exact (MemLp.coeFn_toLp _).mono fun z hz => hz ▸ hM (θ z.1, θ z.2)

private theorem fastField_lip (H : ℝ × ℝ → ℝ) (hH : Continuous H) (M : ℝ)
    (hM : ∀ z, ‖H z‖ ≤ M) (L : ℝ≥0) (hL : LipschitzWith L H)
    (θ ψ : Linfty μ) :
    ‖fastField H hH M hM θ - fastField H hH M hM ψ‖ ≤ L * ‖θ - ψ‖ := by
  apply norm_le_ae (mul_nonneg L.coe_nonneg (norm_nonneg _))
  filter_upwards [Lp.coeFn_sub (fastField H hH M hM θ) (fastField H hH M hM ψ),
    (MemLp.coeFn_toLp _ : fastField H hH M hM θ =ᵐ[μ.prod μ] _),
    (MemLp.coeFn_toLp _ : fastField H hH M hM ψ =ᵐ[μ.prod μ] _),
    Measure.quasiMeasurePreserving_fst.ae (ae_sub_norm_le θ ψ),
    Measure.quasiMeasurePreserving_snd.ae (ae_sub_norm_le θ ψ)] with z hs hf hg h₁ h₂
  change fastField H hH M hM θ z = H (θ z.1, θ z.2) at hf
  change fastField H hH M hM ψ z = H (ψ z.1, ψ z.2) at hg
  rw [hs, Pi.sub_apply, hf, hg]
  exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (max_le h₁ h₂) L.coe_nonneg)

private theorem rowIntegral_coe (f : Linfty (μ.prod μ)) :
    rowIntegral f =ᵐ[μ] row f := by
  unfold rowIntegral
  exact MemLp.coeFn_toLp _

private theorem rowIntegral_lip (f g : Linfty (μ.prod μ)) :
    ‖rowIntegral f - rowIntegral g‖ ≤ ‖f - g‖ := by
  have hf : Integrable f (μ.prod μ) :=
    (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable g (μ.prod μ) :=
    (Lp.memLp g).integrable (by norm_num)
  have hs : MeasurableSet {z : α × α | ‖f z - g z‖ ≤ ‖f - g‖} :=
    measurableSet_le ((Lp.stronglyMeasurable f).sub (Lp.stronglyMeasurable g)).norm.measurable
      measurable_const
  apply norm_le_ae (norm_nonneg _)
  filter_upwards [Lp.coeFn_sub (rowIntegral f) (rowIntegral g),
    rowIntegral_coe f,
    rowIntegral_coe g,
    hf.prod_right_ae, hg.prod_right_ae,
    (Measure.ae_prod_iff_ae_ae hs).mp (ae_sub_norm_le f g)] with x hs h₁ h₂ hi hj h
  change rowIntegral f x = row f x at h₁
  change rowIntegral g x = row g x at h₂
  rw [hs, Pi.sub_apply, h₁, h₂, row, row, ← integral_sub hi hj]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := μ) h

private theorem interaction_coe (P : Coupling) (θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    interaction P θ a =ᵐ[μ.prod μ] fun z => a z * P.phase (θ z.2 - θ z.1) := by
  unfold interaction
  exact MemLp.coeFn_toLp _

private theorem interaction_lip (P : Coupling) (θ ψ : Linfty μ) (a b : Linfty (μ.prod μ)) :
    ‖interaction P θ a - interaction P ψ b‖ ≤
      P.phaseBound * ‖a - b‖ + (2 * P.phaseLip * ‖b‖) * ‖θ - ψ‖ := by
  apply norm_le_ae (by positivity)
  filter_upwards [Lp.coeFn_sub (interaction P θ a) (interaction P ψ b),
    interaction_coe P θ a,
    interaction_coe P ψ b,
    ae_sub_norm_le a b, ae_norm_le b,
    Measure.quasiMeasurePreserving_fst.ae (ae_sub_norm_le θ ψ),
    Measure.quasiMeasurePreserving_snd.ae (ae_sub_norm_le θ ψ)] with z he ha hb hab hba h₁ h₂
  let g := P.phase (θ z.2 - θ z.1)
  let g' := P.phase (ψ z.2 - ψ z.1)
  change interaction P θ a z = a z * g at ha
  change interaction P ψ b z = b z * g' at hb
  rw [he, Pi.sub_apply, ha, hb]
  have hg : ‖g - g'‖ ≤ P.phaseLip * (2 * ‖θ - ψ‖) := by
    have hu : ‖(θ z.2 - θ z.1) - (ψ z.2 - ψ z.1)‖ ≤ 2 * ‖θ - ψ‖ := by
      calc
        _ = ‖(θ z.2 - ψ z.2) - (θ z.1 - ψ z.1)‖ := congrArg norm (by ring)
        _ ≤ ‖θ z.2 - ψ z.2‖ + ‖θ z.1 - ψ z.1‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    exact (P.phase_lipschitz.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left hu P.phaseLip.coe_nonneg)
  calc
    _ = ‖(a z - b z) * g + b z * (g - g')‖ := congrArg norm (by ring)
    _ ≤ ‖(a z - b z) * g‖ + ‖b z * (g - g')‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ * P.phaseBound + ‖b‖ * (P.phaseLip * (2 * ‖θ - ψ‖)) := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul hab (P.phase_bounded _) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hba hg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem velocity_diff (P : Coupling) (ω ν θ ψ : Linfty μ)
    (a b : Linfty (μ.prod μ)) :
    ‖velocity P ω θ a - velocity P ν ψ b‖ ≤
      ‖ω - ν‖ + P.phaseBound * ‖a - b‖ + 2 * P.phaseLip * ‖b‖ * ‖θ - ψ‖ := by
  unfold velocity
  rw [add_sub_add_comm]
  have h := (rowIntegral_lip (interaction P θ a) (interaction P ψ b)).trans
    (interaction_lip P θ ψ a b)
  exact (norm_add_le _ _).trans (by linarith)


private theorem targetWeights_lip (P : Coupling) (θ ψ : Linfty μ) :
    ‖targetWeights P θ - targetWeights P ψ‖ ≤ P.targetLip * ‖θ - ψ‖ :=
  fastField_lip _ _ _ _ _ P.target_lipschitz θ ψ

private theorem targetWeights_bound (P : Coupling) (θ : Linfty μ) :
    ‖targetWeights P θ‖ ≤ P.targetBound :=
  fastField_bound _ _ _ _ θ

private theorem velocity_continuous (P : Coupling) (ω : Linfty μ)
    {θ : ℝ → Linfty μ} {a : ℝ → Linfty (μ.prod μ)}
    (ht : Continuous θ) (ha : Continuous a) :
    Continuous fun t => velocity P ω (θ t) (a t) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero
  · exact fun _ => norm_nonneg _
  · intro s
    simpa only [sub_self, norm_zero, zero_add] using
      velocity_diff P ω ω (θ s) (θ t) (a s) (a t)
  · have h₁ : Tendsto (fun s => ‖a s - a t‖) (𝓝 t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ha.continuousAt
    have h₂ : Tendsto (fun s => ‖θ s - θ t‖) (𝓝 t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ht.continuousAt
    simpa using (tendsto_const_nhds.mul h₁).add (tendsto_const_nhds.mul h₂)

private theorem targetWeights_continuous (P : Coupling) :
    Continuous (targetWeights P : Linfty μ → Linfty (μ.prod μ)) :=
  (LipschitzWith.of_dist_le_mul (K := P.targetLip) fun θ ψ => by
    simpa only [dist_eq_norm] using targetWeights_lip P θ ψ).continuous

private theorem velocity_zero (P : Coupling) (θ : Linfty μ) :
    velocity P 0 θ 0 = 0 := by
  have hi : interaction P θ 0 = 0 := by
    apply Lp.ext
    filter_upwards [interaction_coe P θ 0,
      Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := μ.prod μ)] with z hf hz
    change interaction P θ 0 z = (0 : Linfty (μ.prod μ)) z *
      P.phase (θ z.2 - θ z.1) at hf
    simp [hf]
  have hr : rowIntegral (0 : Linfty (μ.prod μ)) = 0 := by
    apply Lp.ext
    filter_upwards [rowIntegral_coe (0 : Linfty (μ.prod μ)),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := μ.prod μ)),
      Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := μ)] with z hf hrow hz
    change rowIntegral (0 : Linfty (μ.prod μ)) z = row (0 : Linfty (μ.prod μ)) z at hf
    rw [hf, hz, row, integral_eq_zero_of_ae hrow]
    rfl
  simp [velocity, hi, hr]

private theorem velocity_bound (P : Coupling) (ω θ : Linfty μ)
    (a : Linfty (μ.prod μ)) :
    ‖velocity P ω θ a‖ ≤ ‖ω‖ + P.phaseBound * ‖a‖ := by
  simpa [velocity_zero] using
    velocity_diff P ω 0 θ θ a 0

private theorem reduced_phase_growth (P : Coupling) (ε : ℝ) (ω x : Linfty μ)
    (θ : ℝ → Linfty μ) (a : ℝ → Linfty (μ.prod μ))
    (h : IsReducedPath P ε ω x θ a) (t : ℝ) (ht : t ≤ 0) :
    ‖θ t‖ ≤ ‖x‖ + (‖ω‖ + P.phaseBound * P.targetBound) * (-t) := by
  rw [h.2.2.2.2 t ht]
  apply (norm_add_le _ _).trans
  gcongr
  have hbound (s : ℝ) (hs : s ∈ uIoc 0 t) :
      ‖velocity P ω (θ s) (a s)‖ ≤ ‖ω‖ + P.phaseBound * P.targetBound := by
    have hs' : s ≤ 0 := (uIoc_subset_uIcc hs).2.trans (max_eq_left ht).le
    exact (velocity_bound P ω (θ s) (a s)).trans (by
      gcongr
      exact h.2.2.1 s hs')
  simpa [abs_of_nonpos ht] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private theorem fast_term_integrable (P : Coupling) {ε t : ℝ} (hε : 0 < ε)
    {θ : ℝ → Linfty μ} (hθ : Continuous θ) :
    IntegrableOn (fun s => (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • targetWeights P (θ s)) (Iic t) := by
  have hSmooth : Continuous (fun s => (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • targetWeights P (θ s)) := by
    exact (by fun_prop : Continuous fun s => ε⁻¹ * Real.exp (ε⁻¹ * (s - t))).smul
      (targetWeights_continuous P |>.comp hθ)
  have hBound := (integrableOn_exp_mul_Iic (inv_pos.mpr hε) t).const_mul
    (ε⁻¹ * Real.exp (-ε⁻¹ * t) * P.targetBound)
  apply hBound.mono' hSmooth.aestronglyMeasurable
  filter_upwards with s
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hc : ε⁻¹ * (s - t) = ε⁻¹ * s + (-ε⁻¹ * t) := by ring
  rw [hc, Real.exp_add]
  calc
    _ ≤ (ε⁻¹ * (Real.exp (ε⁻¹ * s) * Real.exp (-ε⁻¹ * t))) * P.targetBound :=
      mul_le_mul_of_nonneg_left (targetWeights_bound P _) (by positivity)
    _ = _ := by ring

private theorem fast_difference (P : Coupling) {ε K D : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hkε : 2 * K ≤ ε⁻¹) (hD : 0 ≤ D)
    {θ ψ : ℝ → Linfty μ} {a b : ℝ → Linfty (μ.prod μ)}
    {ω ν x y : Linfty μ}
    (h : IsReducedPath P ε ω x θ a) (h' : IsReducedPath P ε ν y ψ b)
    (hdist : ∀ s ≤ 0, ‖θ s - ψ s‖ ≤ D * Real.exp (-K * s))
    (t : ℝ) (ht : t ≤ 0) :
    ‖a t - b t‖ ≤ (2 * P.targetLip * D) * Real.exp (-K * t) := by
  rw [h.2.2.2.1 t ht, h'.2.2.2.1 t ht]
  rw [← integral_sub (fast_term_integrable P hε h.1) (fast_term_integrable P hε h'.1)]
  let p := ε⁻¹
  let A : ℝ := p * Real.exp (-p * t) * P.targetLip * D
  have hp : 0 < p - K := by dsimp [p]; linarith
  have hi := (integrableOn_exp_mul_Iic hp t).const_mul A
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Iic t) measurableSet_Iic] with s hs
    change s ≤ t at hs
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (p * Real.exp (p * (s - t))) * (P.targetLip * ‖θ s - ψ s‖) :=
        mul_le_mul_of_nonneg_left (targetWeights_lip P _ _) (by positivity)
      _ ≤ (p * Real.exp (p * (s - t))) * (P.targetLip * (D * Real.exp (-K * s))) := by
        gcongr
        exact hdist s (hs.trans ht)
      _ = A * Real.exp ((p - K) * s) := by
        dsimp [A]
        have he : p * (s - t) + (-K * s) = -p * t + (p - K) * s := by ring
        linear_combination (norm := ring) congrArg (fun z => p * P.targetLip * D * z)
          (by rw [← Real.exp_add, ← Real.exp_add, he] :
            Real.exp (p * (s - t)) * Real.exp (-K * s) =
              Real.exp (-p * t) * Real.exp ((p - K) * s))
  · rw [integral_const_mul, integral_exp_mul_Iic hp]
    change A * (Real.exp ((p - K) * t) / (p - K)) ≤ _
    have he : Real.exp (-p * t) * Real.exp ((p - K) * t) = Real.exp (-K * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hratio : p / (p - K) ≤ 2 := (div_le_iff₀ hp).2 (by dsimp [p]; linarith)
    calc
      _ = (p / (p - K)) * (P.targetLip * D * Real.exp (-K * t)) := by
        dsimp [A]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        linear_combination (norm := ring) congrArg
          (fun z => p * P.targetLip * D * (p - K)⁻¹ * z) he
      _ ≤ 2 * (P.targetLip * D * Real.exp (-K * t)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring


private def comparisonConstant (P : Coupling) : ℝ :=
  2 * P.phaseBound * P.targetLip + 2 * P.phaseLip * P.targetBound

private theorem comparisonConstant_nonneg (P : Coupling) : 0 ≤ comparisonConstant P := by
  unfold comparisonConstant
  positivity

private theorem slow_difference (P : Coupling) {ε K D : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hkε : 2 * K ≤ ε⁻¹) (hD : 0 ≤ D)
    {θ ψ : ℝ → Linfty μ} {a b : ℝ → Linfty (μ.prod μ)}
    {ω ν x y : Linfty μ}
    (h : IsReducedPath P ε ω x θ a) (h' : IsReducedPath P ε ν y ψ b)
    (hdist : ∀ s ≤ 0, ‖θ s - ψ s‖ ≤ D * Real.exp (-K * s))
    (t : ℝ) (ht : t ≤ 0) :
    ‖θ t - ψ t‖ ≤ ‖x - y‖ +
      (‖ω - ν‖ + comparisonConstant P * D) / K * Real.exp (-K * t) := by
  have hF := velocity_continuous P ω h.1 h.2.1
  have hF' := velocity_continuous P ν h'.1 h'.2.1
  rw [h.2.2.2.2 t ht, h'.2.2.2.2 t ht, add_sub_add_comm,
    ← intervalIntegral.integral_sub (hF.intervalIntegrable 0 t) (hF'.intervalIntegrable 0 t)]
  apply (norm_add_le _ _).trans
  gcongr
  rw [intervalIntegral.integral_symm t 0, norm_neg, intervalIntegral.integral_of_le ht]
  let B := ‖ω - ν‖ + comparisonConstant P * D
  have hi : IntegrableOn (fun s => B * Real.exp (-K * s)) (Ioc t 0) :=
    ((by fun_prop : Continuous fun s : ℝ => B * Real.exp (-K * s)).intervalIntegrable t 0).1
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc t 0) measurableSet_Ioc] with s hs
    have he : 1 ≤ Real.exp (-K * s) :=
      Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hs.2) hK.le |>.trans_eq (by ring))
    have hfast := fast_difference P hε hK hkε hD h h' hdist s hs.2
    have hslow := hdist s hs.2
    have ha := h'.2.2.1 s hs.2
    calc
      _ ≤ ‖ω - ν‖ + P.phaseBound * ‖a s - b s‖ + 2 * P.phaseLip * ‖b s‖ * ‖θ s - ψ s‖ :=
        velocity_diff P ω ν (θ s) (ψ s) (a s) (b s)
      _ ≤ ‖ω - ν‖ * Real.exp (-K * s) +
            P.phaseBound * (2 * P.targetLip * D * Real.exp (-K * s)) +
            2 * P.phaseLip * P.targetBound * (D * Real.exp (-K * s)) := by
        have hω := mul_le_mul_of_nonneg_left he (norm_nonneg (ω - ν))
        rw [mul_one] at hω
        gcongr
      _ = _ := by dsimp [B, comparisonConstant]; ring
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le ht]
    have hInt : (∫ s in t..(0 : ℝ), Real.exp (-K * s)) = (Real.exp (-K * t) - 1) / K := by
      have hn : -K ≠ 0 := neg_ne_zero.mpr hK.ne'
      rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hn, integral_exp]
      simp [div_eq_mul_inv]
      ring
    rw [hInt]
    have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg (comparisonConstant_nonneg P) hD)
    calc
      _ ≤ B * (Real.exp (-K * t) / K) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hK.le) hB
      _ = _ := by dsimp [B]; ring

private theorem reduced_continuous_dependence (P : Coupling) {ε K : ℝ}
    (hε : 0 < ε) (hK : 1 ≤ K) (hkε : 2 * K ≤ ε⁻¹)
    (hKC : 2 * comparisonConstant P ≤ K)
    {θ ψ : ℝ → Linfty μ} {a b : ℝ → Linfty (μ.prod μ)}
    {ω ν x y : Linfty μ}
    (h : IsReducedPath P ε ω x θ a) (h' : IsReducedPath P ε ν y ψ b) :
    ‖velocity P ω x (a 0) - velocity P ν y (b 0)‖ ≤
      (1 + 2 * comparisonConstant P) * (‖x - y‖ + ‖ω - ν‖) := by
  have hKpos : 0 < K := by linarith
  let S : Set ℝ := (fun t : ℝ => Real.exp (K * t) * ‖θ t - ψ t‖) '' Iic 0
  let D := sSup S
  have hS : BddAbove S := by
    let B := (‖ω‖ + P.phaseBound * P.targetBound) + (‖ν‖ + P.phaseBound * P.targetBound)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨‖x‖ + ‖y‖ + B / K, ?_⟩
    rintro r ⟨t, ht, rfl⟩
    change t ≤ 0 at ht
    have he : Real.exp (K * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hKpos.le ht)
    have he' : Real.exp (K * t) * (-t) ≤ 1 / K := by
      apply (le_div_iff₀ hKpos).2
      have hu : -K * t ≤ Real.exp (-K * t) := by
        linarith [Real.add_one_le_exp (-K * t)]
      calc
        _ = Real.exp (K * t) * (-K * t) := by ring
        _ ≤ Real.exp (K * t) * Real.exp (-K * t) :=
          mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero]
    have ht₁ := reduced_phase_growth P ε ω x θ a h t ht
    have ht₂ := reduced_phase_growth P ε ν y ψ b h' t ht
    calc
      _ ≤ Real.exp (K * t) * (‖x‖ + ‖y‖ + B * (-t)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        dsimp [B]; nlinarith [norm_sub_le (θ t) (ψ t)]
      _ = Real.exp (K * t) * (‖x‖ + ‖y‖) + B * (Real.exp (K * t) * (-t)) := by ring
      _ ≤ 1 * (‖x‖ + ‖y‖) + B * (1 / K) := by gcongr
      _ = _ := by ring
  have hS0 : Real.exp (K * 0) * ‖θ 0 - ψ 0‖ ∈ S := ⟨0, by simp, rfl⟩
  have hD : 0 ≤ D := (by positivity : 0 ≤ Real.exp (K * 0) * ‖θ 0 - ψ 0‖).trans (le_csSup hS hS0)
  have hdist (t : ℝ) (ht : t ≤ 0) : ‖θ t - ψ t‖ ≤ D * Real.exp (-K * t) := by
    have hs : Real.exp (K * t) * ‖θ t - ψ t‖ ≤ D := le_csSup hS ⟨t, ht, rfl⟩
    have he : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
      rw [← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero]
    calc
      _ = Real.exp (-K * t) * (Real.exp (K * t) * ‖θ t - ψ t‖) := by rw [← mul_assoc, he, one_mul]
      _ ≤ _ := by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
  have hineq : D ≤ ‖x - y‖ + (‖ω - ν‖ + comparisonConstant P * D) / K := by
    apply csSup_le ⟨_, hS0⟩
    rintro r ⟨t, ht, rfl⟩
    have hSlow := slow_difference P hε hKpos hkε hD h h' hdist t ht
    have he : Real.exp (K * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hKpos.le ht)
    have he' : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
      rw [← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero]
    calc
      _ ≤ Real.exp (K * t) *
            (‖x - y‖ + (‖ω - ν‖ + comparisonConstant P * D) / K * Real.exp (-K * t)) :=
        mul_le_mul_of_nonneg_left hSlow (Real.exp_pos _).le
      _ = Real.exp (K * t) * ‖x - y‖ + (‖ω - ν‖ + comparisonConstant P * D) / K := by
        rw [mul_add, mul_left_comm (Real.exp (K * t)), he', mul_one]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg (x - y))]
  have hD' : D ≤ 2 * (‖x - y‖ + ‖ω - ν‖) := by
    have hterm : comparisonConstant P * D / K ≤ D / 2 := by
      apply (div_le_iff₀ hKpos).2
      nlinarith [mul_le_mul_of_nonneg_right hKC hD]
    have hfreq : ‖ω - ν‖ / K ≤ ‖ω - ν‖ :=
      div_le_self (norm_nonneg _) hK
    rw [add_div] at hineq
    linarith
  have hx : θ 0 = x := by simpa using h.2.2.2.2 0 le_rfl
  have hy : ψ 0 = y := by simpa using h'.2.2.2.2 0 le_rfl
  have hfast := fast_difference P hε hKpos hkε hD h h' hdist 0 le_rfl
  have hslow := hdist 0 le_rfl
  simp [hx, hy] at hfast hslow
  calc
    _ ≤ ‖ω - ν‖ + P.phaseBound * ‖a 0 - b 0‖ + 2 * P.phaseLip * ‖b 0‖ * ‖x - y‖ :=
      velocity_diff P ω ν x y (a 0) (b 0)
    _ ≤ ‖ω - ν‖ + comparisonConstant P * D := by
      have hcap := h'.2.2.1 0 le_rfl
      unfold comparisonConstant
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left hcap
          (by positivity : 0 ≤ 2 * (P.phaseLip : ℝ))) hslow (norm_nonneg _) (by positivity)
      have ha := mul_le_mul_of_nonneg_left hfast P.phaseBound.coe_nonneg
      linarith only [ha, ht]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hD' (comparisonConstant_nonneg P)
      nlinarith [norm_nonneg (x - y)]

end AdaptiveCompatibility

open AdaptiveCompatibility

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12607.main := by
  intro P _regular ω x ωN xN _stepω _stepx hω hx
  let K := 1 + 2 * comparisonConstant P
  have hK : 1 ≤ K := by dsimp [K]; linarith [comparisonConstant_nonneg P]
  have hKC : 2 * comparisonConstant P ≤ K := by dsimp [K]; linarith
  have hε₀ : 0 < (2 * K)⁻¹ := by apply inv_pos.mpr; linarith
  refine ⟨(2 * K)⁻¹, hε₀, fun k _ => ⟨1, zero_lt_one, ?_⟩⟩
  intro ε hε θ a θN aN ha hN
  refine ⟨velocity P ω x (a 0), ?_, by simpa using pow_nonneg hε.1.le (k + 1)⟩
  have hε' : 2 * K ≤ ε⁻¹ := by
    simpa using (inv_le_inv₀ hε₀ hε.1).2 hε.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdata : Tendsto (fun n => ‖xN n - x‖ + ‖ωN n - ω‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hx).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hω)
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => reduced_continuous_dependence P hε.1 hK hε' hKC (hN n).1 ha)
  simpa using tendsto_const_nhds.mul hdata
