import OMAStatements.S_arxiv_2606_12607
import Mathlib

namespace OMA.A2606

open OMA.S_arxiv_2606_12607 MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

section
variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

theorem ae_norm_le (f : Linfty ν) : ∀ᵐ z ∂ν, ‖f z‖ ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (μ := ν) (f := f)] with z hz
  rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at hz
  simpa using ENNReal.toReal_mono (by simp) hz

theorem norm_le_of_ae [IsFiniteMeasure ν] (f : Linfty ν) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂ν, ‖f z‖ ≤ C) : ‖f‖ ≤ C := by
  have := Lp.norm_le_of_ae_bound hC h
  simpa using this

theorem ae_sub_le (f g : Linfty ν) : ∀ᵐ z ∂ν, ‖f z - g z‖ ≤ ‖f - g‖ := by
  filter_upwards [ae_norm_le (f - g), Lp.coeFn_sub f g] with z hz hz'
  rw [hz', Pi.sub_apply] at hz
  exact hz
end

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem ae_fst {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ z ∂(μ.prod μ), p z.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem ae_snd {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ z ∂(μ.prod μ), p z.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

theorem fastField_ae (H : ℝ × ℝ → ℝ) (hH : Continuous H) (M : ℝ)
    (hM : ∀ z, ‖H z‖ ≤ M) (θ : Linfty μ) :
    fastField H hH M hM θ =ᵐ[μ.prod μ] fun z => H (θ z.1, θ z.2) := by
  unfold fastField
  exact MemLp.coeFn_toLp _

theorem fastField_lip (H : ℝ × ℝ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L H) (hH : Continuous H)
    (M : ℝ) (hM : ∀ z, ‖H z‖ ≤ M) (θ1 θ2 : Linfty μ) :
    ‖fastField H hH M hM θ1 - fastField H hH M hM θ2‖ ≤ L * ‖θ1 - θ2‖ := by
  apply norm_le_of_ae _ (by positivity)
  have h4 := ae_sub_le θ1 θ2
  filter_upwards [fastField_ae H hH M hM θ1, fastField_ae H hH M hM θ2,
    Lp.coeFn_sub (fastField H hH M hM θ1) (fastField H hH M hM θ2), ae_fst h4, ae_snd h4]
    with z e1 e2 e3 e4 e5
  rw [e3, Pi.sub_apply, e1, e2]
  have := hL.dist_le_mul (θ1 z.1, θ1 z.2) (θ2 z.1, θ2 z.2)
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
  rw [Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at e4 e5
  calc |H (θ1 z.1, θ1 z.2) - H (θ2 z.1, θ2 z.2)|
      ≤ L * max |θ1 z.1 - θ2 z.1| |θ1 z.2 - θ2 z.2| := this
    _ ≤ L * ‖θ1 - θ2‖ := by gcongr; exact max_le e4 e5

theorem fastField_norm (H : ℝ × ℝ → ℝ) (hH : Continuous H) (M : ℝ≥0)
    (hM : ∀ z, ‖H z‖ ≤ M) (θ : Linfty μ) : ‖fastField H hH M hM θ‖ ≤ M := by
  apply norm_le_of_ae _ (by positivity)
  filter_upwards [fastField_ae H hH M hM θ] with z e
  rw [e]
  exact hM _

theorem interaction_ae (P : Coupling) (θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    interaction P θ a =ᵐ[μ.prod μ] fun z => a z * P.phase (θ z.2 - θ z.1) := by
  unfold interaction
  exact MemLp.coeFn_toLp _

theorem interaction_lip (P : Coupling) (θ1 θ2 : Linfty μ) (a1 a2 : Linfty (μ.prod μ)) :
    ‖interaction P θ1 a1 - interaction P θ2 a2‖ ≤
      P.phaseBound * ‖a1 - a2‖ + ‖a2‖ * (P.phaseLip * (2 * ‖θ1 - θ2‖)) := by
  apply norm_le_of_ae _ (by positivity)
  have hθ := ae_sub_le θ1 θ2
  filter_upwards [interaction_ae P θ1 a1, interaction_ae P θ2 a2,
    Lp.coeFn_sub (interaction P θ1 a1) (interaction P θ2 a2), ae_fst hθ, ae_snd hθ,
    ae_sub_le a1 a2, ae_norm_le a2] with z e1 e2 e3 e4 e5 e6 e7
  rw [e3, Pi.sub_apply, e1, e2]
  have hp1 := P.phase_bounded (θ1 z.2 - θ1 z.1)
  have hlip := P.phase_lipschitz.dist_le_mul (θ1 z.2 - θ1 z.1) (θ2 z.2 - θ2 z.1)
  rw [Real.dist_eq, Real.dist_eq] at hlip
  rw [Real.norm_eq_abs] at e4 e5 e6 e7 hp1 ⊢
  have hd : |θ1 z.2 - θ1 z.1 - (θ2 z.2 - θ2 z.1)| ≤ 2 * ‖θ1 - θ2‖ := by
    calc |θ1 z.2 - θ1 z.1 - (θ2 z.2 - θ2 z.1)|
        = |(θ1 z.2 - θ2 z.2) - (θ1 z.1 - θ2 z.1)| := by ring_nf
      _ ≤ |θ1 z.2 - θ2 z.2| + |θ1 z.1 - θ2 z.1| := abs_sub _ _
      _ ≤ 2 * ‖θ1 - θ2‖ := by linarith
  set p1 := P.phase (θ1 z.2 - θ1 z.1)
  set p2 := P.phase (θ2 z.2 - θ2 z.1)
  calc |a1 z * p1 - a2 z * p2| = |(a1 z - a2 z) * p1 + a2 z * (p1 - p2)| := by ring_nf
    _ ≤ |(a1 z - a2 z) * p1| + |a2 z * (p1 - p2)| := abs_add_le _ _
    _ = |a1 z - a2 z| * |p1| + |a2 z| * |p1 - p2| := by rw [abs_mul, abs_mul]
    _ ≤ ‖a1 - a2‖ * P.phaseBound + ‖a2‖ * (P.phaseLip * (2 * ‖θ1 - θ2‖)) := by
      gcongr
      exact hlip.trans (by gcongr)
    _ = _ := by ring

theorem interaction_norm (P : Coupling) (θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    ‖interaction P θ a‖ ≤ ‖a‖ * P.phaseBound := by
  apply norm_le_of_ae _ (by positivity)
  filter_upwards [interaction_ae P θ a, ae_norm_le a] with z e1 e2
  rw [e1, norm_mul]
  exact mul_le_mul e2 (P.phase_bounded _) (norm_nonneg _) (norm_nonneg _)

theorem rowIntegral_ae (f : Linfty (μ.prod μ)) : rowIntegral f =ᵐ[μ] row f := by
  unfold rowIntegral
  exact MemLp.coeFn_toLp _

theorem rowIntegral_lip (f g : Linfty (μ.prod μ)) :
    ‖rowIntegral f - rowIntegral g‖ ≤ ‖f - g‖ := by
  apply norm_le_of_ae _ (norm_nonneg _)
  have hfi : Integrable f (μ.prod μ) := (Lp.memLp f).integrable le_top
  have hgi : Integrable g (μ.prod μ) := (Lp.memLp g).integrable le_top
  have hb' := Measure.ae_ae_of_ae_prod (ae_sub_le f g)
  filter_upwards [rowIntegral_ae f, rowIntegral_ae g,
    Lp.coeFn_sub (rowIntegral f) (rowIntegral g), hfi.prod_right_ae, hgi.prod_right_ae, hb']
    with x e1 e2 e3 i1 i2 e4
  rw [e3, Pi.sub_apply, e1, e2, row, row, ← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f - g‖) e4
  simpa [measureReal_def] using this

theorem rowIntegral_norm (f : Linfty (μ.prod μ)) : ‖rowIntegral f‖ ≤ ‖f‖ := by
  apply norm_le_of_ae _ (norm_nonneg _)
  have hb' := Measure.ae_ae_of_ae_prod (ae_norm_le f)
  filter_upwards [rowIntegral_ae f, hb'] with x e1 e4
  rw [e1, row]
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖f‖) e4
  simpa [measureReal_def] using this

theorem velocity_lip (P : Coupling) (ω1 ω2 θ1 θ2 : Linfty μ) (a1 a2 : Linfty (μ.prod μ)) :
    ‖velocity P ω1 θ1 a1 - velocity P ω2 θ2 a2‖ ≤
      ‖ω1 - ω2‖ + (P.phaseBound * ‖a1 - a2‖ + ‖a2‖ * (P.phaseLip * (2 * ‖θ1 - θ2‖))) := by
  unfold velocity
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl ((rowIntegral_lip _ _).trans (interaction_lip _ _ _ _ _)))

theorem velocity_norm (P : Coupling) (ω θ : Linfty μ) (a : Linfty (μ.prod μ)) :
    ‖velocity P ω θ a‖ ≤ ‖ω‖ + ‖a‖ * P.phaseBound := by
  unfold velocity
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((rowIntegral_norm _).trans
    (interaction_norm _ _ _)))

theorem velocity_cont (P : Coupling) (ω : Linfty μ) {θ : ℝ → Linfty μ}
    {a : ℝ → Linfty (μ.prod μ)} (hθ : Continuous θ) (ha : Continuous a) :
    Continuous fun s => velocity P ω (θ s) (a s) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun r => velocity_lip P ω ω (θ r) (θ s) (a r) (a s)) ?_
  have h1 : Tendsto (fun r => ‖a r - a s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (ha.tendsto s)
  have h2 : Tendsto (fun r => ‖θ r - θ s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (hθ.tendsto s)
  have h3 := (h1.const_mul (P.phaseBound : ℝ)).add
    (((h2.const_mul 2).const_mul (P.phaseLip : ℝ)).const_mul ‖a s‖)
  simpa using h3

theorem targetWeights_lip (P : Coupling) (θ1 θ2 : Linfty μ) :
    ‖targetWeights P θ1 - targetWeights P θ2‖ ≤ P.targetLip * ‖θ1 - θ2‖ :=
  fastField_lip _ _ P.target_lipschitz _ _ _ θ1 θ2

theorem targetWeights_norm (P : Coupling) (θ : Linfty μ) :
    ‖targetWeights P θ‖ ≤ P.targetBound :=
  fastField_norm _ _ _ _ θ

theorem targetWeights_cont (P : Coupling) {θ : ℝ → Linfty μ} (hθ : Continuous θ) :
    Continuous fun s => targetWeights P (θ s) := by
  have : LipschitzWith P.targetLip (targetWeights (μ := μ) P) :=
    LipschitzWith.of_dist_le_mul fun θ1 θ2 => by
      rw [dist_eq_norm, dist_eq_norm]
      exact targetWeights_lip P θ1 θ2
  exact this.continuous.comp hθ

theorem kernel_integrable (P : Coupling) {ε : ℝ} (hε : 0 < ε) {θ : ℝ → Linfty μ}
    (hθ : Continuous θ) (t : ℝ) :
    IntegrableOn (fun s => (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • targetWeights P (θ s)) (Iic t) := by
  have hg : IntegrableOn (fun s => (ε⁻¹ * Real.exp (-(ε⁻¹ * t)) * P.targetBound) *
      Real.exp (ε⁻¹ * s)) (Iic t) :=
    (integrableOn_exp_mul_Iic (inv_pos.2 hε) t).const_mul _
  refine hg.mono' ?_ ?_
  · exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).smul
      (targetWeights_cont P hθ)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hk : ε⁻¹ * Real.exp (ε⁻¹ * (s - t)) =
        ε⁻¹ * Real.exp (-(ε⁻¹ * t)) * Real.exp (ε⁻¹ * s) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hk]
    have := targetWeights_norm P (θ s)
    calc ε⁻¹ * Real.exp (-(ε⁻¹ * t)) * Real.exp (ε⁻¹ * s) * ‖targetWeights P (θ s)‖
        ≤ ε⁻¹ * Real.exp (-(ε⁻¹ * t)) * Real.exp (ε⁻¹ * s) * P.targetBound := by gcongr
      _ = _ := by ring

theorem bound_a (P : Coupling) {ε γ Θ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) (hεγ : γ < ε⁻¹)
    (hΘ : 0 ≤ Θ) {θ θ' : ℝ → Linfty μ} (hθ : Continuous θ) (hθ' : Continuous θ') {t : ℝ}
    (ht : t ≤ 0) (hbd : ∀ s ≤ 0, ‖θ' s - θ s‖ ≤ Θ * Real.exp (-γ * s)) :
    ‖(∫ s in Iic t, (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • targetWeights P (θ' s)) -
      ∫ s in Iic t, (ε⁻¹ * Real.exp (ε⁻¹ * (s - t))) • targetWeights P (θ s)‖ ≤
      P.targetLip * Θ * Real.exp (-γ * t) * (ε⁻¹ / (ε⁻¹ - γ)) := by
  rw [← integral_sub (kernel_integrable P hε hθ' t) (kernel_integrable P hε hθ t)]
  set c := ε⁻¹ - γ with hc
  have hc0 : 0 < c := by linarith
  set A := (P.targetLip : ℝ) * Θ * ε⁻¹ * Real.exp (-(ε⁻¹ * t)) with hA
  have hg : IntegrableOn (fun s => A * Real.exp (c * s)) (Iic t) :=
    (integrableOn_exp_mul_Iic hc0 t).const_mul _
  refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun s hs => ?_)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := targetWeights_lip P (θ' s) (θ s)
    have h2 := hbd s (le_trans hs ht)
    have hk : ε⁻¹ * Real.exp (ε⁻¹ * (s - t)) * Real.exp (-γ * s) =
        ε⁻¹ * Real.exp (-(ε⁻¹ * t)) * Real.exp (c * s) := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      rw [hc]
      ring
    calc ε⁻¹ * Real.exp (ε⁻¹ * (s - t)) * ‖targetWeights P (θ' s) - targetWeights P (θ s)‖
        ≤ ε⁻¹ * Real.exp (ε⁻¹ * (s - t)) * (P.targetLip * (Θ * Real.exp (-γ * s))) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = P.targetLip * Θ * (ε⁻¹ * Real.exp (ε⁻¹ * (s - t)) * Real.exp (-γ * s)) := by ring
      _ = A * Real.exp (c * s) := by rw [hk, hA]; ring
  · rw [integral_const_mul, integral_exp_mul_Iic hc0]
    have he : Real.exp (-(ε⁻¹ * t)) * Real.exp (c * t) = Real.exp (-γ * t) := by
      rw [← Real.exp_add]
      congr 1
      rw [hc]
      ring
    rw [div_eq_mul_inv, div_eq_mul_inv, hA,
      show (P.targetLip : ℝ) * Θ * ε⁻¹ * Real.exp (-(ε⁻¹ * t)) * (Real.exp (c * t) * c⁻¹) =
        P.targetLip * Θ * (Real.exp (-(ε⁻¹ * t)) * Real.exp (c * t)) * ε⁻¹ * c⁻¹ by ring, he]
    ring

theorem bound_θ (P : Coupling) {ε : ℝ} {ω x ω' x' : Linfty μ} {θ θ' : ℝ → Linfty μ}
    {a a' : ℝ → Linfty (μ.prod μ)} (h : IsReducedPath P ε ω x θ a)
    (h' : IsReducedPath P ε ω' x' θ' a') (G : ℝ → ℝ) (hG : Continuous G)
    (hle : ∀ s ≤ 0, ‖ω' - ω‖ + (P.phaseBound * ‖a' s - a s‖ +
      ‖a s‖ * (P.phaseLip * (2 * ‖θ' s - θ s‖))) ≤ G s)
    {t : ℝ} (ht : t ≤ 0) :
    ‖θ' t - θ t‖ ≤ ‖x' - x‖ + ∫ s in t..0, G s := by
  obtain ⟨hθc, hac, -, -, hθeq⟩ := h
  obtain ⟨hθc', hac', -, -, hθeq'⟩ := h'
  have hv := velocity_cont P ω hθc hac
  have hv' := velocity_cont P ω' hθc' hac'
  rw [hθeq t ht, hθeq' t ht, add_sub_add_comm,
    ← intervalIntegral.integral_sub (hv'.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    intervalIntegral.integral_symm t 0]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_neg]
  refine intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall fun s hs => ?_) (hG.intervalIntegrable _ _)
  exact (velocity_lip P _ _ _ _ _ _).trans (hle s hs.2)

theorem crude (P : Coupling) {ε : ℝ} {ω x : Linfty μ} {θ : ℝ → Linfty μ}
    {a : ℝ → Linfty (μ.prod μ)} (h : IsReducedPath P ε ω x θ a) {t : ℝ} (ht : t ≤ 0) :
    ‖θ t - x‖ ≤ (‖ω‖ + P.targetBound * P.phaseBound) * (-t) := by
  obtain ⟨-, -, hab, -, hθeq⟩ := h
  rw [hθeq t ht, add_sub_cancel_left]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := ‖ω‖ + P.targetBound * P.phaseBound)
    (f := fun s => velocity P ω (θ s) (a s)) (fun s hs => by
      rw [Set.uIoc_of_ge ht] at hs
      exact (velocity_norm P ω (θ s) (a s)).trans (by gcongr; exact hab s hs.2))
  rw [sub_zero, abs_of_nonpos ht] at this
  exact this

theorem neg_mul_exp_le {γ t : ℝ} (hγ : 0 < γ) (ht : t ≤ 0) :
    (-t) * Real.exp (γ * t) ≤ 1 / γ := by
  have h1 := Real.add_one_le_exp (-(γ * t))
  have h2 : Real.exp (-(γ * t)) * Real.exp (γ * t) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (γ * t) := Real.exp_pos _
  rw [le_div_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]

theorem integral_exp_neg {γ : ℝ} (t : ℝ) (hγ : 0 < γ) :
    ∫ s in t..0, Real.exp (-γ * s) = (Real.exp (-γ * t) - 1) / γ := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.2 hγ.ne'), integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem core (P : Coupling) {ε γ : ℝ} (hε : 0 < ε)
    (hγ1 : 4 * ((P.phaseBound : ℝ) * P.targetLip + P.targetBound * P.phaseLip) + 1 ≤ γ)
    (hεγ : 2 * γ * ε ≤ 1)
    {ω x ω' x' : Linfty μ} {θ θ' : ℝ → Linfty μ} {a a' : ℝ → Linfty (μ.prod μ)}
    (h : IsReducedPath P ε ω x θ a) (h' : IsReducedPath P ε ω' x' θ' a') :
    ‖a' 0 - a 0‖ ≤ 4 * P.targetLip * (‖x' - x‖ + ‖ω' - ω‖ / γ) := by
  have hPb : (0:ℝ) ≤ P.phaseBound := P.phaseBound.2
  have hLt : (0:ℝ) ≤ P.targetLip := P.targetLip.2
  have hTb : (0:ℝ) ≤ P.targetBound := P.targetBound.2
  have hLp : (0:ℝ) ≤ P.phaseLip := P.phaseLip.2
  have hγ : 0 < γ := by nlinarith [mul_nonneg hPb hLt, mul_nonneg hTb hLp]
  have h2γ : 2 * γ ≤ ε⁻¹ := by
    have : 2 * γ ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith)
    rwa [one_div] at this
  have hγε : γ < ε⁻¹ := by linarith
  set r := ε⁻¹ / (ε⁻¹ - γ) with hr
  have hr2 : r ≤ 2 := by rw [hr, div_le_iff₀ (by linarith)]; linarith
  have hr0 : 0 ≤ r := div_nonneg (by positivity) (by linarith)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ‖ω‖ + (P.targetBound : ℝ) * P.phaseBound +
      (‖ω'‖ + (P.targetBound : ℝ) * P.phaseBound) := ⟨_, rfl⟩
  have hcr : ∀ t ≤ 0, ‖θ' t - θ t‖ ≤ ‖x' - x‖ + W * (-t) := by
    intro t ht
    have e1 := crude P h ht
    have e2 := crude P h' ht
    have e3 : θ' t - θ t = (θ' t - x') + (x' - x) - (θ t - x) := by abel
    rw [e3]
    have e4 := (norm_sub_le ((θ' t - x') + (x' - x)) (θ t - x)).trans
      (add_le_add (norm_add_le (θ' t - x') (x' - x)) le_rfl)
    have e5 : ‖θ' t - x'‖ + ‖x' - x‖ + ‖θ t - x‖ ≤ ‖x' - x‖ +
        ((‖ω‖ + (P.targetBound : ℝ) * P.phaseBound) * (-t) +
          (‖ω'‖ + (P.targetBound : ℝ) * P.phaseBound) * (-t)) := by linarith
    refine e4.trans (e5.trans (le_of_eq ?_))
    rw [hW]
    ring
  let u : ℝ → ℝ := fun t => Real.exp (γ * t) * ‖θ' t - θ t‖
  have hVV : 0 ≤ W := by rw [hW]; positivity
  have hbdd : BddAbove (u '' Iic 0) := by
    refine ⟨‖x' - x‖ + W / γ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have e1 := hcr t ht
    have e2 := neg_mul_exp_le hγ ht
    have e3 : Real.exp (γ * t) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hγ.le ht)
    have e5 : 0 < Real.exp (γ * t) := Real.exp_pos _
    have e6 : Real.exp (γ * t) * ‖θ' t - θ t‖ ≤
        Real.exp (γ * t) * (‖x' - x‖ + W * (-t)) := by gcongr
    have e7 : Real.exp (γ * t) * ‖x' - x‖ ≤ ‖x' - x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) e3
    have e8 : W * ((-t) * Real.exp (γ * t)) ≤ W * (1 / γ) :=
      mul_le_mul_of_nonneg_left e2 hVV
    show Real.exp (γ * t) * ‖θ' t - θ t‖ ≤ ‖x' - x‖ + W / γ
    have e9 : Real.exp (γ * t) * (‖x' - x‖ + W * (-t)) =
        Real.exp (γ * t) * ‖x' - x‖ + W * ((-t) * Real.exp (γ * t)) := by ring
    rw [div_eq_mul_one_div]
    linarith
  set Θ := sSup (u '' Iic 0) with hΘdef
  have hu0 : 0 ≤ u 0 := by positivity
  have hΘ0 : 0 ≤ Θ := le_csSup_of_le hbdd ⟨0, (Set.mem_Iic.2 le_rfl), rfl⟩ hu0
  have hΘ : ∀ s ≤ 0, ‖θ' s - θ s‖ ≤ Θ * Real.exp (-γ * s) := by
    intro s hs
    have e := le_csSup hbdd ⟨s, hs, rfl⟩
    have e2 : ‖θ' s - θ s‖ = Real.exp (-γ * s) * u s := by
      show ‖θ' s - θ s‖ = Real.exp (-γ * s) * (Real.exp (γ * s) * ‖θ' s - θ s‖)
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [e2, mul_comm]
    exact mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
  have hA : ∀ t ≤ 0, ‖a' t - a t‖ ≤ P.targetLip * Θ * Real.exp (-γ * t) * r := by
    intro t ht
    rw [h'.2.2.2.1 t ht, h.2.2.2.1 t ht]
    exact bound_a P hε hγ hγε hΘ0 h.1 h'.1 ht hΘ
  set c1 := ‖ω' - ω‖ with hc1def
  set c2 := (P.phaseBound : ℝ) * (P.targetLip * Θ * r) +
    P.targetBound * (P.phaseLip * (2 * Θ)) with hc2def
  have hG : ∀ s ≤ 0, c1 + (P.phaseBound * ‖a' s - a s‖ +
      ‖a s‖ * (P.phaseLip * (2 * ‖θ' s - θ s‖))) ≤ c1 + c2 * Real.exp (-γ * s) := by
    intro s hs
    have e1 := hA s hs
    have e2 := hΘ s hs
    have e3 := h.2.2.1 s hs
    have e4 : 0 < Real.exp (-γ * s) := Real.exp_pos _
    calc c1 + (P.phaseBound * ‖a' s - a s‖ + ‖a s‖ * (P.phaseLip * (2 * ‖θ' s - θ s‖)))
        ≤ c1 + (P.phaseBound * (P.targetLip * Θ * Real.exp (-γ * s) * r) +
          P.targetBound * (P.phaseLip * (2 * (Θ * Real.exp (-γ * s))))) := by gcongr
      _ = c1 + c2 * Real.exp (-γ * s) := by rw [hc2def]; ring
  have hc2 : c2 ≤ γ / 2 * Θ := by
    have k1 : (P.phaseBound : ℝ) * (P.targetLip * Θ * r) ≤
        P.phaseBound * (P.targetLip * Θ * 2) := by gcongr
    have k2 : 2 * ((P.phaseBound : ℝ) * P.targetLip + P.targetBound * P.phaseLip) * Θ ≤
        γ / 2 * Θ := by
      apply mul_le_mul_of_nonneg_right _ hΘ0
      linarith
    rw [hc2def]
    linarith
  have hc20 : 0 ≤ c2 := by positivity
  have hU : ∀ t ≤ 0, u t ≤ ‖x' - x‖ + c1 / γ + Θ / 2 := by
    intro t ht
    have e1 := bound_θ P h h' (fun s => c1 + c2 * Real.exp (-γ * s)) (by fun_prop) hG ht
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun s => c2 * Real.exp (-γ * s)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_exp_neg t hγ, smul_eq_mul] at e1
    have e2 := neg_mul_exp_le hγ ht
    have e3 : Real.exp (γ * t) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hγ.le ht)
    have e4 : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by rw [← Real.exp_add]; simp
    have e5 : 0 < Real.exp (γ * t) := Real.exp_pos _
    have hc1 : 0 ≤ c1 := norm_nonneg _
    have e6 : Real.exp (γ * t) * ‖θ' t - θ t‖ ≤ Real.exp (γ * t) *
        (‖x' - x‖ + ((0 - t) * c1 + c2 * ((Real.exp (-γ * t) - 1) / γ))) := by gcongr
    have e7 : Real.exp (γ * t) *
        (‖x' - x‖ + ((0 - t) * c1 + c2 * ((Real.exp (-γ * t) - 1) / γ))) =
        Real.exp (γ * t) * ‖x' - x‖ + c1 * ((-t) * Real.exp (γ * t)) +
          c2 / γ * (Real.exp (γ * t) * Real.exp (-γ * t) - Real.exp (γ * t)) := by
      field_simp
      ring
    rw [e4] at e7
    have e8 : Real.exp (γ * t) * ‖x' - x‖ ≤ ‖x' - x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) e3
    have e9 : c1 * ((-t) * Real.exp (γ * t)) ≤ c1 * (1 / γ) := mul_le_mul_of_nonneg_left e2 hc1
    have e10 : c2 / γ * (1 - Real.exp (γ * t)) ≤ c2 / γ := by
      have : 0 ≤ c2 / γ := by positivity
      exact mul_le_of_le_one_right this (by linarith)
    have e11 : c2 / γ ≤ Θ / 2 := by
      rw [div_le_iff₀ hγ]
      linarith [hc2]
    show Real.exp (γ * t) * ‖θ' t - θ t‖ ≤ ‖x' - x‖ + c1 / γ + Θ / 2
    rw [div_eq_mul_one_div c1]
    linarith
  have hΘle : Θ ≤ 2 * (‖x' - x‖ + c1 / γ) := by
    have : Θ ≤ ‖x' - x‖ + c1 / γ + Θ / 2 :=
      csSup_le ⟨u 0, 0, (Set.mem_Iic.2 le_rfl), rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hU t ht)
    linarith
  have e := hA 0 le_rfl
  rw [mul_zero, Real.exp_zero, mul_one] at e
  calc ‖a' 0 - a 0‖ ≤ P.targetLip * Θ * r := e
    _ ≤ P.targetLip * (2 * (‖x' - x‖ + c1 / γ)) * 2 := by gcongr
    _ = 4 * P.targetLip * (‖x' - x‖ + c1 / γ) := by ring

end OMA.A2606

open OMA.A2606 OMA.S_arxiv_2606_12607 MeasureTheory Filter Set in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12607.main := by
  intro P _ ω x ωN xN _ _ hω hx
  set γ : ℝ := 4 * ((P.phaseBound : ℝ) * P.targetLip + P.targetBound * P.phaseLip) + 1
    with hγdef
  have hγ : 0 < γ := by positivity
  refine ⟨1 / (2 * γ), by positivity, fun k _ => ⟨1, one_pos, fun ε hε θ a θN aN h hN => ?_⟩⟩
  have hε0 : 0 < ε := hε.1
  have hεγ : 2 * γ * ε ≤ 1 := by
    have := hε.2
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨velocity P ω x (a 0), ?_, by rw [sub_self, norm_zero]; positivity⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => ‖ωN n - ω‖ + ((P.phaseBound : ℝ) *
      (4 * P.targetLip * (‖xN n - x‖ + ‖ωN n - ω‖ / γ)) +
      P.targetBound * (P.phaseLip * (2 * ‖xN n - x‖)))) (fun _ => norm_nonneg _)
    (fun n => ?_) ?_
  · have hc := core P hε0 le_rfl hεγ h (hN n).1
    have hv := velocity_lip P (ωN n) ω (xN n) x (aN n 0) (a 0)
    have ha0 := h.2.2.1 0 le_rfl
    refine hv.trans ?_
    gcongr
  · have h1 : Tendsto (fun n => ‖ωN n - ω‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hω
    have h2 : Tendsto (fun n => ‖xN n - x‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hx
    have h3 := h1.add ((((h2.add (h1.div_const γ)).const_mul
      (4 * (P.targetLip : ℝ))).const_mul (P.phaseBound : ℝ)).add
      (((h2.const_mul 2).const_mul (P.phaseLip : ℝ)).const_mul (P.targetBound : ℝ)))
    simpa using h3
