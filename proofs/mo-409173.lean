import OMAStatements.S_mo_409173
import Mathlib

/-!
# A dual with almost complemented interval L¹ copies and no isometric copy

Source: https://mathoverflow.net/questions/409173
Credit: @ihor-sokoliuk

The predual is a graph quotient. Its dual norm is the original norm plus the
norm of an injective Hilbertian perturbation. The perturbation becomes small
on successive isometric blocks of interval L¹, while enforcing strict convexity.
-/
namespace PositiveSplit

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private def dom (o : K) : Submodule ℝ ((C(K, ℝ)) × (C(K, ℝ))) where
  carrier := {v | ∀ t, v.1 t + v.2 t = v.1 o + v.2 o}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t
    change (x.1 t + y.1 t) + (x.2 t + y.2 t) = (x.1 o + y.1 o) + (x.2 o + y.2 o)
    linarith [hx t, hy t]
  smul_mem' := by
    intro c x hx t
    change c * x.1 t + c * x.2 t = c * x.1 o + c * x.2 o
    rw [← mul_add, ← mul_add, hx t]

private noncomputable def partialForm (o : K) (f : (C(K, ℝ)) →L[ℝ] ℝ) : ((C(K, ℝ)) × (C(K, ℝ))) →ₗ[ℝ] ℝ where
  toFun x := (f x.1 - f x.2 + ‖f‖ * (x.1 o + x.2 o)) / 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem positive_split (o : K) (f : (C(K, ℝ)) →L[ℝ] ℝ) :
    ∃ p q : (C(K, ℝ)) →ₚ[ℝ] ℝ, (∀ x, p x - q x = f x) ∧ p 1 + q 1 = ‖f‖ := by
  let P := (partialForm o f).toPMap (dom o)
  let S := PointedCone.positive ℝ ((C(K, ℝ)) × (C(K, ℝ)))
  have hn : ∀ x : P.domain, (x : (C(K, ℝ)) × (C(K, ℝ))) ∈ S → 0 ≤ P x := by
    rintro ⟨⟨a,b⟩, hab⟩ hpos
    change 0 ≤ (f a - f b + ‖f‖ * (a o + b o)) / 2
    have hpos' : (0 ≤ a) ∧ (0 ≤ b) := hpos
    have hnorm : ‖a - b‖ ≤ a o + b o := by
      apply ((a-b).norm_le (add_nonneg (hpos'.1 o) (hpos'.2 o))).mpr
      intro t
      change |a t - b t| ≤ a o + b o
      have ht : a t + b t = a o + b o := hab t
      have ha : 0 ≤ a t := hpos'.1 t
      have hb : 0 ≤ b t := hpos'.2 t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hf := (f.le_opNorm (a-b)).trans (mul_le_mul_of_nonneg_left hnorm f.opNorm_nonneg)
    rw [map_sub, Real.norm_eq_abs, abs_le] at hf
    linarith [hf.1]
  have hd : ∀ y : (C(K, ℝ)) × (C(K, ℝ)), ∃ x : P.domain, (x : (C(K, ℝ)) × (C(K, ℝ))) + y ∈ S := by
    rintro ⟨a,b⟩
    let c := max ‖a‖ ‖b‖
    let d : (C(K, ℝ)) := ContinuousMap.const K c
    refine ⟨⟨(d,d), fun _ => rfl⟩, ?_⟩
    change (0 ≤ d + a) ∧ (0 ≤ d + b)
    constructor <;> intro t <;> change 0 ≤ c + _
    · linarith [a.neg_norm_le_apply t, show ‖a‖ ≤ c from le_max_left _ _]
    · linarith [b.neg_norm_le_apply t, show ‖b‖ ≤ c from le_max_right _ _]
  obtain ⟨g, he, hp⟩ := riesz_extension S P hn hd
  let p := PositiveLinearMap.mk₀ (g.comp (LinearMap.inl ℝ (C(K, ℝ)) (C(K, ℝ))))
    (fun x hx => hp (x,0) (show (0 ≤ x) ∧ (0 ≤ (0 : (C(K, ℝ)))) from ⟨hx, le_rfl⟩))
  let q := PositiveLinearMap.mk₀ (g.comp (LinearMap.inr ℝ (C(K, ℝ)) (C(K, ℝ))))
    (fun x hx => hp (0,x) (show (0 ≤ (0 : (C(K, ℝ)))) ∧ (0 ≤ x) from ⟨le_rfl, hx⟩))
  refine ⟨p,q,?_,?_⟩
  · intro x
    have hmem : (x,-x) ∈ dom o := fun t => by simp
    have h := he ⟨(x,-x),hmem⟩
    change g (x,-x) = (f x - f (-x) + ‖f‖ * (x o + (-x) o)) / 2 at h
    change g (x,0) - g (0,x) = f x
    rw [← map_sub]
    simpa [sub_eq_add_neg] using h
  · have h := he ⟨((1 : (C(K, ℝ))),1), fun _ => rfl⟩
    change g (1,1) = (f 1 - f 1 + ‖f‖ * (1 + 1)) / 2 at h
    change g (1,0) + g (0,1) = ‖f‖
    rw [← map_add]
    simpa using h.trans (by ring)

end PositiveSplit


open MeasureTheory Set
open scoped CompactlySupported

namespace SignedBridge

abbrev I := Icc (0 : ℝ) 1
abbrev E := C(I, ℝ)

noncomputable def asCompact (p : E →ₚ[ℝ] ℝ) : C_c(I,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun x => p x.toContinuousMap
      map_add' := fun _ _ => map_add p _ _
      map_smul' := fun _ _ => map_smul p _ _ }
    (fun _ hx => p.map_nonneg hx)

noncomputable def posMeasure (p : E →ₚ[ℝ] ℝ) := RealRMK.rieszMeasure (asCompact p)
instance (p : E →ₚ[ℝ] ℝ) : IsFiniteMeasure (posMeasure p) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (asCompact p)))

theorem pos_eval (p : E →ₚ[ℝ] ℝ) (x : E) : ∫ t, x t ∂posMeasure p = p x :=
  RealRMK.integral_rieszMeasure (asCompact p) (CompactlySupportedContinuousMap.continuousMapEquiv x)

theorem pos_mass (p : E →ₚ[ℝ] ℝ) : (posMeasure p).real univ = p 1 := by
  simpa using pos_eval p 1

noncomputable def eval (s : SignedMeasure I) (x : E) : ℝ := ∫ᵛ t, x t ∂<•s

private instance (s : SignedMeasure I) : IsFiniteMeasure s.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]
  infer_instance

private theorem intg (s : SignedMeasure I) (x : E) : s.Integrable (x : I → ℝ) :=
  x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem eval_sub (s t : SignedMeasure I) (x : E) :
    eval (s-t) x = eval s x - eval t x :=
  VectorMeasure.integral_sub_vectorMeasure (intg s x) (intg t x)

theorem eval_pos (a : Measure I) [IsFiniteMeasure a] (x : E) :
    eval a.toSignedMeasure x = ∫ z, x z ∂a := VectorMeasure.integral_toSignedMeasure

theorem represents (f : E →L[ℝ] ℝ) :
    ∃ s : SignedMeasure I, (∀ x, eval s x = f x) ∧ s.totalVariation.real univ ≤ ‖f‖ := by
  obtain ⟨p,q,h,h1⟩ := PositiveSplit.positive_split (0 : unitInterval) f
  let a := posMeasure p
  let b := posMeasure q
  refine ⟨a.toSignedMeasure - b.toSignedMeasure, ?_, ?_⟩
  · intro x
    rw [eval_sub, eval_pos, eval_pos, pos_eval, pos_eval, h]
  · have hv : (a.toSignedMeasure - b.toSignedMeasure).variation ≤ a + b := by
      simpa using (VectorMeasure.variation_sub_le (μ := a.toSignedMeasure) (ν := b.toSignedMeasure))
    rw [SignedMeasure.totalVariation_eq_variation]
    calc
      _ ≤ (a+b).real univ := ENNReal.toReal_mono (measure_ne_top _ _) (hv _)
      _ = a.real univ + b.real univ := by simp [measureReal_def, ENNReal.toReal_add]
      _ = ‖f‖ := by rw [pos_mass, pos_mass, h1]

theorem eval_injective : Function.Injective eval := by
  intro s t he
  let v := s-t
  have hz (x : E) : eval v x = 0 := by rw [eval_sub, congrFun he x, sub_self]
  let a := v.toJordanDecomposition.posPart
  let b := v.toJordanDecomposition.negPart
  have hv : a.toSignedMeasure - b.toSignedMeasure = v := v.toSignedMeasure_toJordanDecomposition
  have hab : a = b := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro x
    have h := hz x.toContinuousMap
    rw [← hv, eval_sub, eval_pos, eval_pos, sub_eq_zero] at h
    exact h
  apply sub_eq_zero.mp
  change v = 0
  rw [← hv, sub_eq_zero]
  exact Measure.toSignedMeasure_congr hab

theorem eval_bound (s : SignedMeasure I) (x : E) :
    ‖eval s x‖ ≤ s.totalVariation.real univ * ‖x‖ := by
  have h := VectorMeasure.norm_integral_le_of_norm_le_const
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
    (μ := s) (Filter.Eventually.of_forall x.norm_coe_le_norm)
  simpa [eval, SignedMeasure.totalVariation_eq_variation, mul_comm] using h

noncomputable def evalDual (s : SignedMeasure I) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := eval s
      map_add' := fun x y => VectorMeasure.integral_fun_add (intg s x) (intg s y)
      map_smul' := fun c x => VectorMeasure.integral_fun_smul _ _ c (x : I → ℝ) }
    (s.totalVariation.real univ) (eval_bound s)

noncomputable def dualMap : SignedMeasure I →ₗ[ℝ] (E →L[ℝ] ℝ) where
  toFun := evalDual
  map_add' s t := by
    apply ContinuousLinearMap.ext
    intro x
    exact VectorMeasure.integral_add_vectorMeasure (intg s x) (intg t x)
  map_smul' c s := by
    apply ContinuousLinearMap.ext
    intro x
    exact VectorMeasure.integral_smul_vectorMeasure (x : I → ℝ) c

theorem dualMap_bijective : Function.Bijective dualMap := by
  constructor
  · intro s t h
    exact eval_injective (funext fun x => DFunLike.congr_fun h x)
  · intro f
    obtain ⟨s,hs,-⟩ := represents f
    exact ⟨s, ContinuousLinearMap.ext hs⟩

noncomputable def equiv : SignedMeasure I ≃ₗ[ℝ] (E →L[ℝ] ℝ) :=
  LinearEquiv.ofBijective dualMap dualMap_bijective

theorem norm_equiv (s : SignedMeasure I) : ‖equiv s‖ = s.totalVariation.real univ := by
  apply le_antisymm
  · exact (equiv s).opNorm_le_bound ENNReal.toReal_nonneg (eval_bound s)
  · obtain ⟨t,ht,hm⟩ := represents (equiv s)
    have he : t = s := eval_injective (funext ht)
    simpa [he] using hm

end SignedBridge



open MeasureTheory
open scoped ENNReal

namespace SingleCoordinate
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

noncomputable def density : Lp ℝ 1 μ →ₗ[ℝ] SignedMeasure α where
  toFun f := μ.withDensityᵥ (f : α → ℝ)
  map_add' f g := (WithDensityᵥEq.congr_ae (Lp.coeFn_add f g)).trans
    (withDensityᵥ_add (L1.integrable_coeFn f) (L1.integrable_coeFn g))
  map_smul' c f := (WithDensityᵥEq.congr_ae (Lp.coeFn_smul c f)).trans
    (withDensityᵥ_smul (f : α → ℝ) c)

theorem density_mass (f : Lp ℝ 1 μ) :
    (density μ f).totalVariation Set.univ = ENNReal.ofReal ‖f‖ := by
  rw [SignedMeasure.totalVariation_eq_variation]
  change (μ.withDensityᵥ (f : α → ℝ)).variation Set.univ = _
  rw [Measure.variation_withDensityᵥ (L1.integrable_coeFn f), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, L1.ofReal_norm_eq_lintegral]

theorem density_injective : Function.Injective (density μ) := by
  intro f g he
  apply Lp.ext
  exact (L1.integrable_coeFn f).ae_eq_of_withDensityᵥ_eq (L1.integrable_coeFn g) he

noncomputable def ac [SigmaFinite μ] : SignedMeasure α →ₗ[ℝ] SignedMeasure α where
  toFun s := s - s.singularPart μ
  map_add' s t := by rw [SignedMeasure.singularPart_add]; abel
  map_smul' c s := by rw [SignedMeasure.singularPart_smul, RingHom.id_apply, smul_sub]

theorem ac_density [SigmaFinite μ] (f : Lp ℝ 1 μ) : ac μ (density μ f) = density μ f := by
  change _ - (density μ f).singularPart μ = _
  have hs : (0 : SignedMeasure α) = (density μ f).singularPart μ :=
    SignedMeasure.eq_singularPart 0 (f : α → ℝ) VectorMeasure.MutuallySingular.zero_left
      (by simp [density])
  rw [← hs, sub_zero]

noncomputable def derivative (s : SignedMeasure α) : Lp ℝ 1 μ :=
  (s.integrable_rnDeriv μ).toL1 (s.rnDeriv μ)

theorem density_derivative [SigmaFinite μ] (s : SignedMeasure α) :
    density μ (derivative μ s) = ac μ s := by
  have h := (s.integrable_rnDeriv μ).coeFn_toL1
  change μ.withDensityᵥ _ = s - s.singularPart μ
  rw [derivative, WithDensityᵥEq.congr_ae h, eq_sub_iff_add_eq, add_comm]
  exact s.singularPart_add_withDensity_rnDeriv_eq μ

noncomputable def retract [SigmaFinite μ] : SignedMeasure α →ₗ[ℝ] Lp ℝ 1 μ where
  toFun := derivative μ
  map_add' s t := by
    apply density_injective μ
    rw [map_add, density_derivative, density_derivative, density_derivative, map_add]
  map_smul' c s := by
    apply density_injective μ
    rw [RingHom.id_apply, map_smul, density_derivative, density_derivative, map_smul]

theorem retract_density [SigmaFinite μ] (f : Lp ℝ 1 μ) : retract μ (density μ f) = f := by
  apply density_injective μ
  exact (density_derivative μ _).trans (ac_density μ f)

theorem retract_bound [SigmaFinite μ] (s : SignedMeasure α) :
    ENNReal.ofReal ‖retract μ s‖ ≤ s.totalVariation Set.univ := by
  let p := s.toJordanDecomposition.posPart
  let q := s.toJordanDecomposition.negPart
  have hreal (t : ℝ≥0∞) : ‖t.toReal‖ₑ ≤ t := by
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  rw [L1.ofReal_norm_eq_lintegral]
  calc
    _ = ∫⁻ x, ‖s.rnDeriv μ x‖ₑ ∂μ := by
      apply lintegral_congr_ae
      exact (s.integrable_rnDeriv μ).coeFn_toL1.fun_comp (fun x : ℝ => ‖x‖ₑ)
    _ ≤ ∫⁻ x, p.rnDeriv μ x + q.rnDeriv μ x ∂μ := by
      apply lintegral_mono
      intro x
      exact enorm_sub_le.trans (add_le_add (hreal _) (hreal _))
    _ = _ := lintegral_add_left (Measure.measurable_rnDeriv _ _) _
    _ ≤ s.totalVariation Set.univ := add_le_add (Measure.lintegral_rnDeriv_le (μ := p) (ν := μ))
      (Measure.lintegral_rnDeriv_le (μ := q) (ν := μ))

end SingleCoordinate



open MeasureTheory Set

namespace IntervalTransport

abbrev I := Icc (0 : ℝ) 1
noncomputable abbrev restricted := volume.restrict I
noncomputable def clamp : ℝ → I := projIcc 0 1 zero_le_one

theorem clamp_preserving : MeasurePreserving clamp restricted volume := by
  have hm : Measurable clamp := continuous_projIcc.measurable
  constructor
  · exact hm
  · change Measure.map clamp (volume.restrict unitInterval) = _
    rw [← unitInterval.measurePreserving_coe.map_eq, Measure.map_map hm measurable_subtype_coe]
    have h : clamp ∘ (Subtype.val : I → ℝ) = id := by
      funext x
      exact projIcc_val zero_le_one x
    rw [h, Measure.map_id]

noncomputable def onInterval : Lp ℝ 1 restricted →ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure I) :=
  Lp.compMeasurePreservingₗᵢ ℝ Subtype.val unitInterval.measurePreserving_coe

noncomputable def onReal : Lp ℝ 1 (volume : Measure I) →ₗᵢ[ℝ] Lp ℝ 1 restricted :=
  Lp.compMeasurePreservingₗᵢ ℝ clamp clamp_preserving

theorem onInterval_onReal (g : Lp ℝ 1 (volume : Measure I)) :
    onInterval (onReal g) = g := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ g) = g
  rw [← Lp.compMeasurePreserving_comp_apply]
  have h : clamp ∘ (Subtype.val : I → ℝ) = id := by
    funext x
    exact projIcc_val zero_le_one x
  simp [h]

noncomputable def equiv : Lp ℝ 1 restricted ≃ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure I) :=
  LinearIsometryEquiv.ofSurjective onInterval (fun g => ⟨onReal g, onInterval_onReal g⟩)

end IntervalTransport



namespace WeightedSynthesis

open scoped ENNReal

abbrev H := lp (fun _ : ℕ => ℝ) 2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def coord (n : ℕ) : H →L[ℝ] ℝ := lp.evalCLM ℝ _ 2 n

theorem norm_coord (n : ℕ) : ‖coord n‖ ≤ 1 := by
  apply (coord n).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  change ‖x n‖ ≤ ‖x‖
  exact lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) x n

noncomputable def synth (z : ℕ → E) : H →L[ℝ] E :=
  ∑' n, (coord n).smulRight (z n)

theorem sum_terms (z : ℕ → E) (hz : Summable fun n => ‖z n‖) :
    Summable fun n => (coord n).smulRight (z n) := by
  apply Summable.of_norm_bounded hz
  intro n
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_coord n)

theorem synth_apply (z : ℕ → E) (hz : Summable fun n => ‖z n‖) (x : H) :
    synth z x = ∑' n, x n • z n := by
  exact ((ContinuousLinearMap.apply ℝ E x).map_tsum (sum_terms z hz))

theorem synth_single (z : ℕ → E) (hz : Summable fun n => ‖z n‖) (n : ℕ) :
    synth z (lp.single 2 n 1) = z n := by
  rw [synth_apply z hz, tsum_eq_single n]
  · simp
  · intro j hj
    rw [lp.single_apply_ne _ _ _ hj, zero_smul]

theorem adjoint_injective (z : ℕ → E) (hz : Summable fun n => ‖z n‖)
    (hsep : ∀ f g : E →L[ℝ] ℝ, (∀ n, f (z n) = g (z n)) → f = g) :
    Function.Injective (fun f : E →L[ℝ] ℝ => f.comp (synth z)) := by
  intro f g he
  apply hsep
  intro n
  have h := DFunLike.congr_fun he (lp.single 2 n 1)
  simpa only [ContinuousLinearMap.comp_apply, synth_single z hz] using h

theorem norm_comp_le (z : ℕ → E) (hz : Summable fun n => ‖z n‖) (f : E →L[ℝ] ℝ)
    (b : ℕ → ℝ) (hb : Summable b) (hf : ∀ n, ‖f (z n)‖ ≤ b n) :
    ‖f.comp (synth z)‖ ≤ ∑' n, b n := by
  have hb0 : ∀ n, 0 ≤ b n := fun n => (norm_nonneg _).trans (hf n)
  apply (f.comp (synth z)).opNorm_le_bound (tsum_nonneg hb0)
  intro x
  have hs : Summable (fun n => x n • z n) := by
    apply Summable.of_norm_bounded (hz.mul_left ‖x‖)
    intro n
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) x n) (norm_nonneg _)
  rw [ContinuousLinearMap.comp_apply, synth_apply z hz, f.map_tsum hs]
  apply tsum_of_norm_bounded (hb.hasSum.mul_right ‖x‖)
  intro n
  rw [map_smul, norm_smul, mul_comm (b n)]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) x n) (hf n) (norm_nonneg _) (norm_nonneg _)

end WeightedSynthesis


namespace WeightedSynthesis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def blockGen (g : ℕ → ℕ → E) (n : ℕ) : E :=
  ((2 : ℝ)⁻¹ ^ n) • g n.unpair.1 n.unpair.2

omit [CompleteSpace E] in
theorem blockGen_bound (g : ℕ → ℕ → E) (hg : ∀ i j, ‖g i j‖ ≤ 1) (n : ℕ) :
    ‖blockGen g n‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  rw [blockGen, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hg _ _)

omit [CompleteSpace E] in
theorem blockGen_summable (g : ℕ → ℕ → E) (hg : ∀ i j, ‖g i j‖ ≤ 1) :
    Summable (fun n => ‖blockGen g n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (blockGen_bound g hg)
  simpa only [one_div] using summable_geometric_two

theorem blockGen_separates (g : ℕ → ℕ → E) (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (hsep : ∀ f k : E →L[ℝ] ℝ, (∀ i j, f (g i j) = k (g i j)) → f = k) :
    Function.Injective (fun f : E →L[ℝ] ℝ => f.comp (synth (blockGen g))) := by
  apply adjoint_injective _ (blockGen_summable _ hg)
  intro f k he
  apply hsep
  intro i j
  have h := he (Nat.pair i j)
  simpa [blockGen, smul_eq_mul] using h

theorem block_adjoint_bound (g : ℕ → ℕ → E) (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (m : ℕ) (f : E →L[ℝ] ℝ) (hsupp : ∀ i j, i ≠ m → f (g i j) = 0) :
    ‖f.comp (synth (blockGen g))‖ ≤ (2 * (2 : ℝ)⁻¹ ^ m) * ‖f‖ := by
  let w := fun n : ℕ => if m ≤ n then (2 : ℝ)⁻¹ ^ n else 0
  have hw : Summable w := by
    simpa only [w, ← Set.piecewise_eq_indicator, one_div] using!
      summable_geometric_two.indicator {n | m ≤ n}
  have bound (n : ℕ) : ‖f (blockGen g n)‖ ≤ w n * ‖f‖ := by
    by_cases h : m ≤ n
    · rw [show w n = (2 : ℝ)⁻¹ ^ n from if_pos h, mul_comm]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (blockGen_bound g hg n) (norm_nonneg _))
    · have hn : n.unpair.1 ≠ m := by have := Nat.unpair_left_le n; omega
      simp [blockGen, hsupp _ _ hn, w, h]
  calc
    _ ≤ ∑' n, w n * ‖f‖ := norm_comp_le _ (blockGen_summable _ hg) _ _ (hw.mul_right _) bound
    _ = _ := by rw [tsum_mul_right, tsum_geometric_inv_two_ge]

end WeightedSynthesis



namespace CoordinateModel

open scoped ENNReal
open TopologicalSpace

abbrev Blocks (V : Type*) [NormedAddCommGroup V] := lp (fun _ : ℕ => V) 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def put (m : ℕ) : V →L[ℝ] Blocks V :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => V) 1 m

noncomputable def get (m : ℕ) : Blocks V →L[ℝ] V :=
  lp.evalCLM ℝ (fun _ : ℕ => V) 1 m

theorem norm_put (m : ℕ) (v : V) : ‖put m v‖ = ‖v‖ :=
  lp.norm_single (E := fun _ : ℕ => V) (by norm_num : (0:ℝ≥0∞) < 1) m v

theorem get_bound (m : ℕ) (x : Blocks V) : ‖get m x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num : (1:ℝ≥0∞) ≠ 0) x m

theorem get_put (m : ℕ) (v : V) : get m (put m v) = v :=
  lp.single_apply_self (E := fun _ : ℕ => V) 1 m v

theorem get_put_ne {i m : ℕ} (h : m ≠ i) (v : V) : get m (put i v) = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ => V) 1 i v h

theorem dual_embed_norm (m : ℕ) (f : V →L[ℝ] ℝ) : ‖f.comp (get m)‖ = ‖f‖ := by
  apply le_antisymm
  · apply (f.comp (get m)).opNorm_le_bound f.opNorm_nonneg
    intro x
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (get_bound m x) f.opNorm_nonneg)
  · apply f.opNorm_le_bound (f.comp (get m)).opNorm_nonneg
    intro v
    have h := (f.comp (get m)).le_opNorm (put m v)
    simpa only [ContinuousLinearMap.comp_apply, get_put, norm_put] using h

noncomputable def test [SeparableSpace V] (j : ℕ) : V :=
  (max 1 ‖denseSeq V j‖)⁻¹ • denseSeq V j

theorem norm_test [SeparableSpace V] (j : ℕ) : ‖test (V := V) j‖ ≤ 1 := by
  have hp : 0 < max 1 ‖denseSeq V j‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [test, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp, mul_one]
  exact le_max_right _ _

theorem separates [SeparableSpace V] (f k : Blocks V →L[ℝ] ℝ)
    (h : ∀ i j : ℕ, f (put i (test j)) = k (put i (test j))) : f = k := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  apply DFunLike.coe_injective
  apply (denseRange_denseSeq V).equalizer (f.comp (put i)).continuous (k.comp (put i)).continuous
  funext j
  change f (put i (denseSeq V j)) = k (put i (denseSeq V j))
  have hp : (max 1 ‖denseSeq V j‖)⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  simpa only [test, map_smul, smul_eq_mul, mul_right_inj' hp] using h i j

abbrev IntervalFunctions := C(Set.Icc (0 : ℝ) 1, ℝ)


end CoordinateModel



namespace DualSumNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_le_of_eval_le (f : E →L[ℝ] ℝ) {c : ℝ}
    (h : ∀ x : E, ‖x‖ ≤ 1 → f x ≤ c) : ‖f‖ ≤ c := by
  rw [← f.sSup_unitClosedBall_eq_norm]
  apply csSup_le
  · exact ⟨_, 0, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hnx : ‖x‖ ≤ 1 := by simpa using hx
    change ‖f x‖ ≤ c
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hl := h (-x) (by simpa using hnx)
      simpa only [map_neg, neg_le] using hl
    · exact h x hnx

/-- Pullback along (x,h) ↦ x+Sh realizes the sum of the old dual norm
and the norm of the adjoint image. The domain product carries the max norm. -/
theorem norm_coprod (f : E →L[ℝ] ℝ) (g : F →L[ℝ] ℝ) :
    ‖f.coprod g‖ = ‖f‖ + ‖g‖ := by
  apply le_antisymm
  · apply norm_le_of_eval_le
    rintro ⟨x,y⟩ hxy
    have h : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := max_le_iff.mp hxy
    change f x + g y ≤ _
    apply add_le_add
    · exact (le_abs_self _).trans (by simpa using f.le_opNorm_of_le h.1)
    · exact (le_abs_self _).trans (by simpa using g.le_opNorm_of_le h.2)
  · apply le_sub_iff_add_le.mp
    apply norm_le_of_eval_le
    intro x hx
    apply le_sub_iff_add_le.mpr
    rw [add_comm, ← le_sub_iff_add_le]
    apply norm_le_of_eval_le
    intro y hy
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    have h := (f.coprod g).le_opNorm_of_le (x := (x,y)) (max_le hx hy)
    exact (le_abs_self _).trans (by simpa using h)

end DualSumNorm




namespace GraphQuotient

variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem norm_comp_mkQL (B : Submodule ℝ E) (f : (E ⧸ B) →L[ℝ] V) :
    ‖f.comp B.mkQL‖ = ‖f‖ := by
  apply le_antisymm
  · apply (f.comp B.mkQL).opNorm_le_bound f.opNorm_nonneg
    intro x
    exact (f.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le B x) (norm_nonneg _))
  · let c := ‖f.comp B.mkQL‖
    have hc : 0 ≤ c := norm_nonneg _
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro y
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (c + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have he : δ * (c + 1) = ε := div_mul_cancel₀ _ (by linarith)
    obtain ⟨x, hx, hnorm⟩ := Submodule.Quotient.norm_mk_lt y hδ
    have hbound : ‖f y‖ ≤ c * ‖x‖ := by
      rw [← hx]
      exact (f.comp B.mkQL).le_opNorm x
    have := mul_le_mul_of_nonneg_left hnorm.le hc
    nlinarith

noncomputable abbrev graphMap (S : H →L[ℝ] E) := (ContinuousLinearMap.id ℝ E).coprod S
noncomputable abbrev graphKer (S : H →L[ℝ] E) := (graphMap S).ker

noncomputable def descend (S : H →L[ℝ] E) (f : E →L[ℝ] ℝ) :
    ((E × H) ⧸ graphKer S) →L[ℝ] ℝ :=
  (graphKer S).liftQL (f.comp (graphMap S)) (by
    intro x hx
    change f (graphMap S x) = 0
    rw [show graphMap S x = 0 from hx, map_zero])

theorem descend_comp (S : H →L[ℝ] E) (f : E →L[ℝ] ℝ) :
    (descend S f).comp (graphKer S).mkQL = f.coprod (f.comp S) := by
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  change f (x + S y) = f x + f (S y)
  exact map_add f _ _

noncomputable def recover (S : H →L[ℝ] E) (g : ((E × H) ⧸ graphKer S) →L[ℝ] ℝ) :
    E →L[ℝ] ℝ := g.comp ((graphKer S).mkQL.comp (ContinuousLinearMap.inl ℝ E H))

theorem recover_descend (S : H →L[ℝ] E) (f : E →L[ℝ] ℝ) :
    recover S (descend S f) = f := by
  ext x
  change f (x + S 0) = f x
  simp

theorem descend_recover (S : H →L[ℝ] E) (g : ((E × H) ⧸ graphKer S) →L[ℝ] ℝ) :
    descend S (recover S g) = g := by
  ext z
  obtain ⟨⟨x,y⟩, rfl⟩ := (graphKer S).mkQ_surjective z
  apply congrArg g
  apply (Submodule.Quotient.eq (graphKer S)).mpr
  change graphMap S ((x + S y, 0) - (x,y)) = 0
  rw [map_sub]
  change (x + S y + S 0) - (x + S y) = 0
  simp

end GraphQuotient


namespace GraphQuotient

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem norm_descend (S : H →L[ℝ] E) (f : E →L[ℝ] ℝ) :
    ‖descend S f‖ = ‖f‖ + ‖f.comp S‖ := by
  rw [← norm_comp_mkQL (graphKer S), descend_comp, DualSumNorm.norm_coprod]

end GraphQuotient


open MeasureTheory Set
open scoped symmDiff

namespace IntervalL1Obstruction

noncomputable abbrev unitVolume := volume.restrict (Icc (0 : ℝ) 1)
noncomputable abbrev intervalL1 := Lp ℝ 1 unitVolume

theorem halfIndicators : ∃ u v : intervalL1,
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖u + v‖ = 2 ∧ dist u v = 2 := by
  let s := Ioc (0 : ℝ) (1/2)
  let t := Ioc (1/2 : ℝ) 1
  have hs : MeasurableSet s := measurableSet_Ioc
  have ht : MeasurableSet t := measurableSet_Ioc
  have hd : Disjoint s t := Ioc_disjoint_Ioc_of_le le_rfl
  have hs' : s ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1.le, hx.2.trans (by norm_num)⟩
  have ht' : t ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨le_trans (by norm_num : 0 ≤ (1/2:ℝ)) hx.1.le, hx.2⟩
  have hms : unitVolume.real s = 1/2 := by
    rw [unitVolume, measureReal_restrict_apply hs, inter_eq_left.mpr hs']
    norm_num [s, Real.volume_real_Ioc]
  have hmt : unitVolume.real t = 1/2 := by
    rw [unitVolume, measureReal_restrict_apply ht, inter_eq_left.mpr ht']
    norm_num [t, Real.volume_real_Ioc]
  have hfs : unitVolume s ≠ ⊤ := measure_ne_top _ _
  have hft : unitVolume t ≠ ⊤ := measure_ne_top _ _
  have hmu : unitVolume.real (s ∪ t) = 1 := by
    rw [measureReal_union hd ht hfs hft, hms, hmt]; norm_num
  refine ⟨indicatorConstLp 1 hs hfs (2:ℝ), indicatorConstLp 1 ht hft (2:ℝ), ?_, ?_, ?_, ?_⟩
  · norm_num [norm_indicatorConstLp, hms]
  · norm_num [norm_indicatorConstLp, hmt]
  · rw [← indicatorConstLp_disjoint_union hs ht hfs hft hd]
    norm_num [norm_indicatorConstLp, hmu]
  · rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp (by norm_num) (by norm_num)]
    norm_num [hd.symmDiff_eq_sup, sup_eq_union, hmu]

theorem no_linearIsometry (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] : IsEmpty (intervalL1 →ₗᵢ[ℝ] E) := by
  constructor
  intro T
  obtain ⟨u, v, hu, hv, huv, hd⟩ := halfIndicators
  have he : T u = T v := eq_of_norm_eq_of_norm_add_eq (by simp [hu, hv])
    (by rw [← T.map_add, T.norm_map, T.norm_map, T.norm_map, huv, hu, hv]; norm_num)
  have := T.injective he
  simp [this] at hd

end IntervalL1Obstruction



namespace DualRenorming

variable {D H F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original norm plus a separating Hilbertian seminorm. -/
noncomputable def gauge (J : D →ₗ[ℝ] H) (x : D) : ℝ := ‖x‖ + ‖J x‖

/-- Equality in the triangle inequality for the new norm forces the two
vectors onto the same ray. -/
theorem strict_triangle [StrictConvexSpace ℝ H] (J : D →ₗ[ℝ] H)
    (hJ : Function.Injective J) {x y : D} (h : ¬ SameRay ℝ x y) :
    gauge J (x + y) < gauge J x + gauge J y := by
  have h' : ¬ SameRay ℝ (J x) (J y) := fun hh => h (hJ.sameRay_map_iff.mp hh)
  have ha := norm_add_lt_of_not_sameRay h'
  have hb := norm_add_le x y
  unfold gauge
  rw [map_add]
  linarith

/-- A space with two non-collinear additive-norm vectors cannot embed
linearly and isometrically for the new norm. -/
theorem no_exact_copy [StrictConvexSpace ℝ H] (J : D →ₗ[ℝ] H)
    (hJ : Function.Injective J) {u v : F} (huv : ¬ SameRay ℝ u v)
    (hadd : ‖u + v‖ = ‖u‖ + ‖v‖) (T : F →ₗ[ℝ] D) (hT : Function.Injective T) :
    ¬ ∀ f, gauge J (T f) = ‖f‖ := by
  intro hiso
  have hn : ¬ SameRay ℝ (T u) (T v) := fun h => huv (hT.sameRay_map_iff.mp h)
  have hlt := strict_triangle J hJ hn
  rw [← map_add, hiso, hiso, hiso, hadd] at hlt
  exact (lt_irrefl _) hlt

/-- A projection stays nearly contractive if the additional seminorm
is small on its range. -/
theorem projection_bound (J : D →ₗ[ℝ] H) (P : D →ₗ[ℝ] D) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ x, ‖P x‖ ≤ ‖x‖) (hsmall : ∀ x, ‖J (P x)‖ ≤ δ * ‖P x‖) (x : D) :
    gauge J (P x) ≤ (1 + δ) * gauge J x := by
  calc
    gauge J (P x) ≤ (1 + δ) * ‖P x‖ := by unfold gauge; linarith [hsmall x]
    _ ≤ (1 + δ) * ‖x‖ := by gcongr; exact hp x
    _ ≤ (1 + δ) * gauge J x := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact le_add_of_nonneg_right (norm_nonneg _)

end DualRenorming



open MeasureTheory
open OMA.S_mo_409173

namespace IntervalCounterexample
noncomputable section

abbrev V := SignedBridge.E
abbrev B := CoordinateModel.Blocks V
abbrev D := B →L[ℝ] ℝ
abbrev H := WeightedSynthesis.H

noncomputable def pre {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (s : A →L[ℝ] B) :
    (B →L[ℝ] ℝ) →ₗ[ℝ] (A →L[ℝ] ℝ) where
  toFun f := f.comp s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def generators (i j : ℕ) : B :=
  CoordinateModel.put i (CoordinateModel.test j)

theorem generator_norm (i j : ℕ) : ‖generators i j‖ ≤ 1 := by
  rw [generators, CoordinateModel.norm_put]
  exact CoordinateModel.norm_test j

noncomputable def S : H →L[ℝ] B := WeightedSynthesis.synth (WeightedSynthesis.blockGen generators)
abbrev X := (B × H) ⧸ GraphQuotient.graphKer S
instance closedKer : IsClosed (GraphQuotient.graphKer S : Set (B × H)) :=
  (GraphQuotient.graphMap S).isClosed_ker
abbrev DX := X →L[ℝ] ℝ

noncomputable def recoverL : DX →ₗ[ℝ] D where
  toFun := GraphQuotient.recover S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recover_bij : Function.Bijective recoverL := by
  exact ⟨Function.LeftInverse.injective (f := recoverL) (g := GraphQuotient.descend S)
    (GraphQuotient.descend_recover S), fun f => ⟨GraphQuotient.descend S f, GraphQuotient.recover_descend S f⟩⟩

noncomputable def down : D ≃ₗ[ℝ] DX := (LinearEquiv.ofBijective recoverL recover_bij).symm

theorem down_apply (f : D) : down f = GraphQuotient.descend S f :=
  recover_bij.1 ((down.symm_apply_apply f).trans (GraphQuotient.recover_descend S f).symm)

theorem norm_down (f : D) : ‖down f‖ = ‖f‖ + ‖f.comp S‖ := by
  rw [down_apply, GraphQuotient.norm_descend]

noncomputable def localIn : L1unit →ₗ[ℝ] (V →L[ℝ] ℝ) :=
  SignedBridge.equiv.toLinearMap.comp ((SingleCoordinate.density volume).comp
    IntervalTransport.equiv.toLinearEquiv.toLinearMap)

noncomputable def localOut : (V →L[ℝ] ℝ) →ₗ[ℝ] L1unit :=
  IntervalTransport.equiv.symm.toLinearEquiv.toLinearMap.comp
    ((SingleCoordinate.retract volume).comp SignedBridge.equiv.symm.toLinearMap)

theorem local_norm (x : L1unit) : ‖localIn x‖ = ‖x‖ := by
  change ‖SignedBridge.equiv (SingleCoordinate.density volume (IntervalTransport.equiv x))‖ = _
  rw [SignedBridge.norm_equiv, measureReal_def, SingleCoordinate.density_mass,
    ENNReal.toReal_ofReal (norm_nonneg _), IntervalTransport.equiv.norm_map]

theorem local_left (x : L1unit) : localOut (localIn x) = x := by
  simp [localIn, localOut, SingleCoordinate.retract_density]

theorem local_out_bound (f : V →L[ℝ] ℝ) : ‖localOut f‖ ≤ ‖f‖ := by
  change ‖IntervalTransport.equiv.symm _‖ ≤ _
  rw [IntervalTransport.equiv.symm.norm_map]
  let s := SignedBridge.equiv.symm f
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (SingleCoordinate.retract_bound volume s)
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h
  exact h.trans_eq ((SignedBridge.norm_equiv s).symm.trans
    (congrArg norm (SignedBridge.equiv.apply_symm_apply f)))

noncomputable def embedL (m : ℕ) : L1unit →ₗ[ℝ] DX :=
  down.toLinearMap.comp ((pre (CoordinateModel.get m)).comp localIn)

noncomputable def extractL (m : ℕ) : DX →ₗ[ℝ] L1unit :=
  localOut.comp ((pre (CoordinateModel.put m)).comp down.symm.toLinearMap)

theorem left_inv (m : ℕ) (x : L1unit) : extractL m (embedL m x) = x := by
  change localOut (((down.symm (down _)).comp (CoordinateModel.put m))) = _
  rw [down.symm_apply_apply]
  have hh : ((localIn x).comp (CoordinateModel.get m)).comp (CoordinateModel.put m) = localIn x := by
    ext y
    change localIn x (CoordinateModel.get m (CoordinateModel.put m y)) = localIn x y
    rw [CoordinateModel.get_put]
  exact (congrArg localOut hh).trans (local_left x)

theorem extract_bound (m : ℕ) (y : DX) : ‖extractL m y‖ ≤ ‖y‖ := by
  let f := down.symm y
  have h : ‖f.comp (CoordinateModel.put m)‖ ≤ ‖f‖ := by
    apply (f.comp (CoordinateModel.put m)).opNorm_le_bound f.opNorm_nonneg
    intro v
    change ‖f (CoordinateModel.put m v)‖ ≤ ‖f‖ * ‖v‖
    simpa only [CoordinateModel.norm_put] using f.le_opNorm (CoordinateModel.put m v)
  have hd : ‖f‖ + ‖f.comp S‖ = ‖y‖ :=
    (norm_down f).symm.trans (congrArg norm (down.apply_symm_apply y))
  exact (local_out_bound _).trans (h.trans (by linarith [norm_nonneg (f.comp S)]))

noncomputable def δ (m : ℕ) : ℝ := 2 * (2 : ℝ)⁻¹ ^ m

theorem embed_bounds (m : ℕ) (x : L1unit) :
    ‖x‖ ≤ ‖embedL m x‖ ∧ ‖embedL m x‖ ≤ (1 + δ m) * ‖x‖ := by
  let f := (localIn x).comp (CoordinateModel.get m)
  have hn : ‖f‖ = ‖x‖ := (CoordinateModel.dual_embed_norm _ _).trans (local_norm x)
  have hsmall : ‖f.comp S‖ ≤ δ m * ‖f‖ := by
    apply WeightedSynthesis.block_adjoint_bound generators generator_norm m
    intro i j hi
    change localIn x (CoordinateModel.get m (CoordinateModel.put i _)) = 0
    rw [CoordinateModel.get_put_ne hi.symm, map_zero]
  change ‖x‖ ≤ ‖down f‖ ∧ ‖down f‖ ≤ _
  rw [norm_down]
  rw [hn] at *
  constructor <;> linarith [norm_nonneg (f.comp S)]

set_option maxHeartbeats 800000 in
theorem almost (ε : ℝ) (hε : 0 < ε) : AlmostComplCopy DX ε := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hd : δ m ≤ ε := by unfold δ; linarith
  let T : L1unit →L[ℝ] DX := LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := L1unit) (F := DX)
    (embedL m) (1 + δ m) (fun x => (embed_bounds m x).2)
  let R : DX →L[ℝ] L1unit := LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := DX) (F := L1unit) (extractL m) 1 (by
    intro x; rw [one_mul]; exact extract_bound m x)
  have hl (x : L1unit) : R (T x) = x := left_inv m x
  have hT (x : L1unit) : ‖T x‖ ≤ (1+ε)*‖x‖ :=
    (embed_bounds m x).2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  refine ⟨T,T.comp R, fun x => ⟨(embed_bounds m x).1,hT x⟩, ?_, ?_, ?_⟩
  · intro y
    change T (R (T (R y))) = T (R y)
    rw [hl]
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨R z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨T z,congrArg T (hl z)⟩
  · have hc : 0 ≤ 1 + ε := by linarith
    apply ContinuousLinearMap.opNorm_le_bound (E := DX) (F := DX) (σ₁₂ := RingHom.id ℝ) (T.comp R) hc
    intro y
    change ‖T (R y)‖ ≤ _
    exact (hT (R y)).trans (mul_le_mul_of_nonneg_left (extract_bound m y) hc)

noncomputable def J : D →ₗ[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearEquiv.toLinearMap.comp (pre S)

theorem not_exact : ¬ IsomComplCopy DX := by
  rintro ⟨T,_,_,_,_⟩
  have hinj : Function.Injective J :=
    (InnerProductSpace.toDual ℝ H).symm.injective.comp
      (WeightedSynthesis.blockGen_separates generators generator_norm CoordinateModel.separates)
  obtain ⟨u,v,hu,hv,hs,hd⟩ := IntervalL1Obstruction.halfIndicators
  have hn : ¬ SameRay ℝ u v := by
    intro h
    have he := h.eq_of_norm_eq (hu.trans hv.symm)
    simp [he] at hd
  let A := down.symm.toLinearMap.comp T.toLinearMap
  have hainj : Function.Injective A := fun _ _ h => T.injective (down.symm.injective h)
  have hsum : ‖u+v‖ = ‖u‖ + ‖v‖ := by linarith
  have hbad := @DualRenorming.no_exact_copy D H L1unit _ _ _ _ _ _ _ J hinj u v hn hsum A hainj
  apply hbad
  intro x
  change ‖A x‖ + ‖(InnerProductSpace.toDual ℝ H).symm ((A x).comp S)‖ = ‖x‖
  rw [(InnerProductSpace.toDual ℝ H).symm.norm_map, ← norm_down]
  exact (congrArg norm (down.apply_symm_apply (T x))).trans (T.norm_map x)

end
end IntervalCounterexample

open IntervalCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_409173.main :=
  ⟨X, inferInstance, inferInstance, inferInstance, almost, not_exact⟩
