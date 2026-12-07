import OMAStatements.S_mo_255704
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Disproof of MathOverflow 255704 (Question 1)

Source: https://mathoverflow.net/questions/255704
Author: Matt Rosenzweig (2016-11-26)

We give a complete negative answer to Question 1 at `d = 1` and `p = 2`: after constructing the
unitary Plancherel spatial Fourier transform `Fx` on `L²(ℝ; ℂ)`, the unitary Plancherel space-time
Fourier transform `Ftx` on `L²(ℝ × ℝ; ℂ)`, and the free Schrödinger propagator `S(t) = e^{i t Δ}`,
we disprove **both** uniform `U_Δ²` estimates simultaneously:

1. **Spatial Fourier positive part** `v(t) = 𝓕_x⁻¹[Re(𝓕_x[u(t)])⁺]`: taking the single-atom free
   solution `u_M(t) = 1_{[0, 2M+1)}(t) S(t) φ` with `𝓕_x[φ] = √2 · 1_{[1/2, 1]}`, the quadratic
   variation `∑_{k < 2M} ‖S(-s_{k+1}) v(s_{k+1}) - S(-s_k) v(s_k)‖_{L²}²` along `s_k = k / (4π)`
   grows linearly in `M` by an explicit three-point trigonometric lower bound on `[82/100, 83/100]`,
   whereas every `g ∈ U²` obeys the Hadac–Herr–Koch `2`-variation bound `≤ 4 ‖g‖_{U²}²`.
2. **Space-time Fourier positive part** `v = 𝓕_{t,x}⁻¹[Re(𝓕_{t,x}[u])⁺]`: taking the two-atom odd
   modulation `u(t) = (i 1_{[0, 1)}(t) - i 1_{[-1, 0)}(t)) S(t) φ` of the normalized Gaussian
   `φ(x) = 2^{1/4} e^{-π x²}` (`‖u‖_{U_Δ²} ≤ 2`), the shifted space-time symbol
   `𝓕_{t,x}[u](τ, ξ) = φ(ξ) (1 - cos(2π σ)) / (π σ)` (`σ = τ + 2π ξ²`) is purely real, non-negative
   for `σ > 0`, and non-positive for `σ < 0`. Pairing `v` against the Gaussian wavepackets
   `Ψ_ε(t, x) = ε⁻¹ e^{-π t² / ε²} S(t) φ(x)` via Plancherel produces the logarithmically
   divergent integral `∫_0^∞ e^{-π ε² σ²} (1 - cos(2π σ)) / (π σ) dσ → ∞` as `ε → 0⁺`, contradicting
   the uniform time-slice bound `sup_t ‖v(t)‖_{L²} ≤ ‖v‖_{U_Δ²} ≤ 2 C`.
-/

noncomputable section

open scoped ComplexInnerProductSpace ENNReal FourierTransform Real Topology
open Complex Filter MeasureTheory OMA.S_mo_255704 SchwartzMap Set

namespace Mo255704

/-! ## Section 1: Plancherel Fourier transforms and free Schrödinger group in dimension `1` -/

/-- On `L¹(E) ∩ L²(E)`, the unitary Plancherel transform `Lp.fourierTransformₗᵢ E ℂ` agrees almost
everywhere with the classical Fourier integral `ξ ↦ ∫ x, e^{-2π i ⟪x, ξ⟫} f(x) dx`. -/
lemma fourierTransform_ae_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : Lp (α := E) ℂ 2) (hf : Integrable f volume) :
    ∀ᵐ ξ : E ∂volume,
      Lp.fourierTransformₗᵢ E ℂ f ξ =
        ∫ x : E, cexp (-2 * ↑π * I * ↑(inner ℝ x ξ)) * f x := by
  have hcont : Continuous (fun ξ : E => 𝓕 (f : E → ℂ) ξ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hloc_f : LocallyIntegrable (Lp.fourierTransformₗᵢ E ℂ f) volume :=
    (Lp.memLp (Lp.fourierTransformₗᵢ E ℂ f)).locallyIntegrable (by norm_num)
  have hloc : LocallyIntegrable
      (fun ξ : E => Lp.fourierTransformₗᵢ E ℂ f ξ - 𝓕 (f : E → ℂ) ξ) volume :=
    hloc_f.sub hcont.locallyIntegrable
  have hzero :
      (fun ξ : E => Lp.fourierTransformₗᵢ E ℂ f ξ - 𝓕 (f : E → ℂ) ξ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro g hg_smooth hg_cpt
    have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
      Complex.ofRealCLM.contDiff.comp hg_smooth
    let ψ : 𝓢(E, ℂ) := hψ_cpt.toSchwartzMap hψ_smooth
    have hψ_apply : ∀ ξ : E, ψ ξ = (g ξ : ℂ) := fun _ => rfl
    have htd := congr_arg (fun T : 𝓢'(E, ℂ) => T ψ) (Lp.fourier_toTemperedDistribution_eq f)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at htd
    have hflip :
        ∫ x : E, (𝓕 (ψ : E → ℂ) x) • (f x) =
          ∫ ξ : E, (ψ ξ) • (𝓕 (f : E → ℂ) ξ) := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
        Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf
      have hLflip : (innerₗ E).flip = innerₗ E := by
        ext x y
        exact real_inner_comm x y
      rw [hLflip] at h
      exact h
    have hEq :
        ∫ ξ : E, g ξ • Lp.fourierTransformₗᵢ E ℂ f ξ =
          ∫ ξ : E, g ξ • 𝓕 (f : E → ℂ) ξ := by
      have h1 : ∫ ξ : E, g ξ • Lp.fourierTransformₗᵢ E ℂ f ξ =
          ∫ ξ : E, (ψ ξ) • (Lp.fourierTransformₗᵢ E ℂ f) ξ := by
        refine integral_congr_ae (ae_of_all volume fun ξ => ?_)
        change g ξ • (Lp.fourierTransformₗᵢ E ℂ f) ξ = (ψ ξ) • (Lp.fourierTransformₗᵢ E ℂ f) ξ
        rw [hψ_apply, Complex.real_smul, smul_eq_mul]
      have h2 : ∫ ξ : E, g ξ • 𝓕 (f : E → ℂ) ξ =
          ∫ ξ : E, (ψ ξ) • 𝓕 (f : E → ℂ) ξ := by
        refine integral_congr_ae (ae_of_all volume fun ξ => ?_)
        change g ξ • 𝓕 (f : E → ℂ) ξ = (ψ ξ) • 𝓕 (f : E → ℂ) ξ
        rw [hψ_apply, Complex.real_smul, smul_eq_mul]
      have htd' : ∫ x : E, (𝓕 ψ) x • f x =
          ∫ ξ : E, (ψ ξ) • (Lp.fourierTransformₗᵢ E ℂ f) ξ := htd
      rw [h1, ← htd']
      change ∫ x : E, (𝓕 (ψ : E → ℂ) x) • f x = _
      rw [hflip, h2]
    have hint1 : Integrable (fun ξ : E => g ξ • Lp.fourierTransformₗᵢ E ℂ f ξ) volume :=
      hloc_f.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    have hint2 : Integrable (fun ξ : E => g ξ • 𝓕 (f : E → ℂ) ξ) volume :=
      hcont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hg_smooth.continuous hg_cpt
    have hsub :
        (fun ξ : E => g ξ • (Lp.fourierTransformₗᵢ E ℂ f ξ - 𝓕 (f : E → ℂ) ξ)) =
          (fun ξ : E => g ξ • Lp.fourierTransformₗᵢ E ℂ f ξ - g ξ • 𝓕 (f : E → ℂ) ξ) := by
      ext ξ
      exact smul_sub (g ξ) _ _
    rw [hsub, integral_sub hint1 hint2, hEq, sub_self]
  filter_upwards [hzero] with ξ hξ
  have h1 : Lp.fourierTransformₗᵢ E ℂ f ξ = 𝓕 (f : E → ℂ) ξ := sub_eq_zero.mp hξ
  rw [h1, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  dsimp only
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Measure-preserving equivalence `e₁ : (Fin 1 → ℝ) ≃ᵐ ℝ`. -/
def equivSpatial1 : (Fin 1 → ℝ) ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

lemma mp_equivSpatial1 : MeasurePreserving equivSpatial1 volume volume :=
  volume_preserving_funUnique (Fin 1) ℝ

lemma mp_equivSpatial1_symm : MeasurePreserving equivSpatial1.symm volume volume :=
  mp_equivSpatial1.symm equivSpatial1

/-- Measure-preserving linear isometry equivalence `L²(Fin 1 → ℝ; ℂ) ≃ₗᵢ[ℂ] L²(ℝ; ℂ)`. -/
def lpEquivSpatial1 : SpatialL2 1 ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ equivSpatial1.symm mp_equivSpatial1_symm)
    (Lp.compMeasurePreservingₗ ℂ equivSpatial1 mp_equivSpatial1)
    (by
      ext1 f
      change Lp.compMeasurePreserving equivSpatial1.symm mp_equivSpatial1_symm
        (Lp.compMeasurePreserving equivSpatial1 mp_equivSpatial1 f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : equivSpatial1 ∘ equivSpatial1.symm = id :=
        funext equivSpatial1.apply_symm_apply
      simp [hid])
    (by
      ext1 f
      change Lp.compMeasurePreserving equivSpatial1 mp_equivSpatial1
        (Lp.compMeasurePreserving equivSpatial1.symm mp_equivSpatial1_symm f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : equivSpatial1.symm ∘ equivSpatial1 = id :=
        funext equivSpatial1.symm_apply_apply
      simp [hid])

/-- Unitary Plancherel spatial Fourier transform on `SpatialL2 1`. -/
def spatialFT : SpatialL2 1 ≃ₗᵢ[ℂ] SpatialL2 1 :=
  lpEquivSpatial1.trans ((Lp.fourierTransformₗᵢ ℝ ℂ).trans lpEquivSpatial1.symm)

lemma isSpatialFourier_spatialFT : IsSpatialFourier spatialFT := by
  intro f hf
  have hcoe1 : (lpEquivSpatial1 f : ℝ → ℂ) =ᵐ[volume] f ∘ equivSpatial1.symm :=
    Lp.coeFn_compMeasurePreserving f mp_equivSpatial1_symm
  have hf1 : Integrable (lpEquivSpatial1 f) volume :=
    ((mp_equivSpatial1_symm.integrable_comp_emb
      equivSpatial1.symm.measurableEmbedding).mpr hf).congr hcoe1.symm
  have hft := fourierTransform_ae_eq (lpEquivSpatial1 f) hf1
  let g : Lp (α := ℝ) ℂ 2 := Lp.fourierTransformₗᵢ ℝ ℂ (lpEquivSpatial1 f)
  have hcoe2 : (spatialFT f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] g ∘ equivSpatial1 :=
    Lp.coeFn_compMeasurePreserving g mp_equivSpatial1
  have hft_pull : ∀ᵐ ξ : Fin 1 → ℝ ∂volume,
      g (equivSpatial1 ξ) =
        ∫ r : ℝ, cexp (-2 * ↑π * I * ↑(inner ℝ r (equivSpatial1 ξ))) * lpEquivSpatial1 f r :=
    mp_equivSpatial1.quasiMeasurePreserving.tendsto_ae.eventually hft
  filter_upwards [hcoe2, hft_pull] with ξ hξ1 hξ2
  rw [hξ1, Function.comp_apply, hξ2]
  have hcongr :
      ∫ r : ℝ, cexp (-2 * ↑π * I * ↑(inner ℝ r (equivSpatial1 ξ))) * lpEquivSpatial1 f r =
        ∫ r : ℝ, cexp (-2 * ↑π * I * ↑(r * ξ 0)) * f (equivSpatial1.symm r) := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe1] with r hr
    rw [hr, Function.comp_apply]
    have hinn : inner ℝ r (equivSpatial1 ξ) = r * ξ 0 := by
      simp [equivSpatial1, mul_comm]
    rw [hinn]
  rw [hcongr]
  have hchg := mp_equivSpatial1_symm.integral_comp equivSpatial1.symm.measurableEmbedding
    (fun x : Fin 1 → ℝ => cexp (-2 * ↑π * I * ↑(x 0 * ξ 0)) * f x)
  simpa [Fin.sum_univ_one, equivSpatial1] using hchg

/-- Measure-preserving equivalence `e₂ : ℝ × (Fin 1 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2)`. -/
def equivSpacetime1 : (ℝ × (Fin 1 → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.refl ℝ).prodCongr equivSpatial1).trans
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

lemma mp_equivSpacetime1 : MeasurePreserving equivSpacetime1 volume volume :=
  ((PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm (MeasurableEquiv.finTwoArrow (α := ℝ)))).comp
    ((MeasurePreserving.id volume).prod mp_equivSpatial1)

lemma mp_equivSpacetime1_symm : MeasurePreserving equivSpacetime1.symm volume volume :=
  mp_equivSpacetime1.symm equivSpacetime1

lemma inner_equivSpacetime1 (z q : ℝ × (Fin 1 → ℝ)) :
    inner ℝ (equivSpacetime1 z) (equivSpacetime1 q) = z.1 * q.1 + z.2 0 * q.2 0 := by
  have h0 : ∀ p : ℝ × (Fin 1 → ℝ), (equivSpacetime1 p).ofLp 0 = p.1 := fun _ => rfl
  have h1 : ∀ p : ℝ × (Fin 1 → ℝ), (equivSpacetime1 p).ofLp 1 = p.2 0 := fun _ => rfl
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [h0, h1, RCLike.inner_apply, conj_trivial]
  ring

/-- Measure-preserving linear isometry equivalence
`SpacetimeL2 1 ≃ₗᵢ[ℂ] L²(EuclideanSpace ℝ (Fin 2); ℂ)`. -/
def lpEquivSpacetime1 : SpacetimeL2 1 ≃ₗᵢ[ℂ] Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 2 :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ equivSpacetime1.symm mp_equivSpacetime1_symm)
    (Lp.compMeasurePreservingₗ ℂ equivSpacetime1 mp_equivSpacetime1)
    (by
      ext1 f
      change Lp.compMeasurePreserving equivSpacetime1.symm mp_equivSpacetime1_symm
        (Lp.compMeasurePreserving equivSpacetime1 mp_equivSpacetime1 f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : equivSpacetime1 ∘ equivSpacetime1.symm = id :=
        funext equivSpacetime1.apply_symm_apply
      simp [hid])
    (by
      ext1 f
      change Lp.compMeasurePreserving equivSpacetime1 mp_equivSpacetime1
        (Lp.compMeasurePreserving equivSpacetime1.symm mp_equivSpacetime1_symm f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : equivSpacetime1.symm ∘ equivSpacetime1 = id :=
        funext equivSpacetime1.symm_apply_apply
      simp [hid])

/-- Unitary Plancherel space-time Fourier transform on `SpacetimeL2 1`. -/
def spacetimeFT : SpacetimeL2 1 ≃ₗᵢ[ℂ] SpacetimeL2 1 :=
  lpEquivSpacetime1.trans
    ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ).trans lpEquivSpacetime1.symm)

lemma isSpacetimeFourier_spacetimeFT : IsSpacetimeFourier spacetimeFT := by
  intro U hU
  have hcoe1 : (lpEquivSpacetime1 U : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      U ∘ equivSpacetime1.symm :=
    Lp.coeFn_compMeasurePreserving U mp_equivSpacetime1_symm
  have hU1 : Integrable (lpEquivSpacetime1 U) volume :=
    ((mp_equivSpacetime1_symm.integrable_comp_emb
      equivSpacetime1.symm.measurableEmbedding).mpr hU).congr hcoe1.symm
  have hft := fourierTransform_ae_eq (lpEquivSpacetime1 U) hU1
  let G : Lp (α := EuclideanSpace ℝ (Fin 2)) ℂ 2 :=
    Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ (lpEquivSpacetime1 U)
  have hcoe2 : (spacetimeFT U : (ℝ × (Fin 1 → ℝ)) → ℂ) =ᵐ[volume] G ∘ equivSpacetime1 :=
    Lp.coeFn_compMeasurePreserving G mp_equivSpacetime1
  have hft_pull : ∀ᵐ q : ℝ × (Fin 1 → ℝ) ∂volume,
      G (equivSpacetime1 q) =
        ∫ w : EuclideanSpace ℝ (Fin 2),
          cexp (-2 * ↑π * I * ↑(inner ℝ w (equivSpacetime1 q))) * lpEquivSpacetime1 U w :=
    mp_equivSpacetime1.quasiMeasurePreserving.tendsto_ae.eventually hft
  filter_upwards [hcoe2, hft_pull] with q hq1 hq2
  rw [hq1, Function.comp_apply, hq2]
  have hcongr :
      ∫ w : EuclideanSpace ℝ (Fin 2),
          cexp (-2 * ↑π * I * ↑(inner ℝ w (equivSpacetime1 q))) * lpEquivSpacetime1 U w =
        ∫ w : EuclideanSpace ℝ (Fin 2),
          cexp (-2 * ↑π * I *
            ↑((equivSpacetime1.symm w).1 * q.1 + (equivSpacetime1.symm w).2 0 * q.2 0)) *
            U (equivSpacetime1.symm w) := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe1] with w hw
    rw [hw, Function.comp_apply, ← inner_equivSpacetime1 (equivSpacetime1.symm w) q,
      equivSpacetime1.apply_symm_apply]
  rw [hcongr]
  have hchg := mp_equivSpacetime1_symm.integral_comp equivSpacetime1.symm.measurableEmbedding
    (fun z : ℝ × (Fin 1 → ℝ) =>
      cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * U z)
  simpa [Fin.sum_univ_one] using hchg

/-- The free Schrödinger Fourier phase multiplier `ξ ↦ e^{-4π² i t (ξ 0)²}`. -/
def schrodPhase (t : ℝ) (ξ : Fin 1 → ℝ) : ℂ :=
  cexp (-4 * (↑π) ^ 2 * I * ↑t * ↑((ξ 0) ^ 2))

lemma norm_schrodPhase (t : ℝ) (ξ : Fin 1 → ℝ) : ‖schrodPhase t ξ‖ = 1 := by
  unfold schrodPhase
  have h : -4 * (↑π : ℂ) ^ 2 * I * ↑t * ↑((ξ 0) ^ 2) =
      ((-4 * π ^ 2 * t * (ξ 0) ^ 2 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma continuous_schrodPhase (t : ℝ) : Continuous (schrodPhase t) := by
  unfold schrodPhase
  fun_prop

lemma memLp_schrodPhase_mul (t : ℝ) (f : SpatialL2 1) :
    MemLp (fun ξ : Fin 1 → ℝ => schrodPhase t ξ * f ξ) 2 volume := by
  refine MemLp.mono (Lp.memLp f)
    ((continuous_schrodPhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  exact ae_of_all _ fun ξ => by rw [norm_mul, norm_schrodPhase, one_mul]

/-- Unitary Fourier phase multiplication operator on `SpatialL2 1`. -/
def schrodMulCLM (t : ℝ) : SpatialL2 1 →L[ℂ] SpatialL2 1 :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_schrodPhase_mul t f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_schrodPhase_mul t (f + g)).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((memLp_schrodPhase_mul t f).toLp _)
            ((memLp_schrodPhase_mul t g).toLp _),
          (memLp_schrodPhase_mul t f).coeFn_toLp,
          (memLp_schrodPhase_mul t g).coeFn_toLp] with ξ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h3
        rw [h1, h2, mul_add, h3, h4, h5]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(memLp_schrodPhase_mul t (c • f)).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_schrodPhase_mul t f).toLp _),
          (memLp_schrodPhase_mul t f).coeFn_toLp] with ξ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
        rw [h1, h2, h3, h4]
        ring }
    1
    (fun f => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have heq : eLpNorm ((memLp_schrodPhase_mul t f).toLp _) 2 volume = eLpNorm f 2 volume := by
        refine eLpNorm_congr_norm_ae ?_
        filter_upwards [(memLp_schrodPhase_mul t f).coeFn_toLp] with ξ hξ
        rw [hξ, norm_mul, norm_schrodPhase, one_mul]
      exact (congr_arg ENNReal.toReal heq).le)

/-- The free Schrödinger propagator `S(t) = Fx⁻¹ ∘ e^{-4π² i t |ξ|²} ∘ Fx` on `SpatialL2 1`. -/
def schrodGroup (t : ℝ) : SpatialL2 1 →L[ℂ] SpatialL2 1 :=
  spatialFT.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((schrodMulCLM t).comp spatialFT.toLinearIsometry.toContinuousLinearMap)

lemma isSchrodingerPropagator_schrodGroup :
    IsSchrodingerPropagator spatialFT schrodGroup := by
  intro t f
  have h : spatialFT (schrodGroup t f) = (memLp_schrodPhase_mul t (spatialFT f)).toLp _ :=
    spatialFT.apply_symm_apply _
  rw [h]
  filter_upwards [(memLp_schrodPhase_mul t (spatialFT f)).coeFn_toLp] with ξ hξ
  rw [hξ]
  simp [schrodPhase]

lemma schrodGroup_neg_apply (t : ℝ) (f : SpatialL2 1) :
    schrodGroup (-t) (schrodGroup t f) = f := by
  apply spatialFT.injective
  refine Lp.ext ?_
  filter_upwards [isSchrodingerPropagator_schrodGroup (-t) (schrodGroup t f),
    isSchrodingerPropagator_schrodGroup t f] with ξ h1 h2
  simp only [Fin.sum_univ_one] at h1 h2
  rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
  have h0 : -4 * (↑π : ℂ) ^ 2 * I * ↑(-t) * ↑(ξ 0 ^ 2) +
      -4 * (↑π : ℂ) ^ 2 * I * ↑t * ↑(ξ 0 ^ 2) = 0 := by
    push_cast
    ring
  rw [h0, Complex.exp_zero, one_mul]

lemma norm_schrodGroup (t : ℝ) (f : SpatialL2 1) : ‖schrodGroup t f‖ = ‖f‖ := by
  rw [← spatialFT.norm_map (schrodGroup t f), ← spatialFT.norm_map f, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [isSchrodingerPropagator_schrodGroup t f] with ξ hξ
  simp only [Fin.sum_univ_one] at hξ
  rw [hξ, norm_mul]
  change ‖schrodPhase t ξ‖ * _ = _
  rw [norm_schrodPhase, one_mul]

/-! ## Section 2: Atomic `U²(ℝ; H)` constructors, supremum bound, and `2`-variation bound -/

/-- For a strictly increasing partition `τ : Fin (K + 1) → ℝ`, the half-open intervals
`[τ_k, τ_{k+1})` and final ray `[τ_K, ∞)` refine into a monotone cell map `ℝ → Fin (K + 2)`. -/
lemma atom_cell_representation {H : Type*} [NormedAddCommGroup H] {a : ℝ → H}
    (ha : IsUPAtom 2 a) :
    ∃ (M : ℕ) (cell : ℝ → Fin M) (ψ : Fin M → H),
      Monotone cell ∧ (∑ i : Fin M, ‖ψ i‖ ^ 2 = 1) ∧ ∀ s : ℝ, a s = ψ (cell s) := by
  rcases ha with ⟨K, τ, φ, φTail, hτ, hnorm, ha_eq⟩
  have hcov : ∀ s : ℝ, τ 0 ≤ s → s < τ (Fin.last K) →
      ∃ k : Fin K, s ∈ Ico (τ k.castSucc) (τ k.succ) := by
    intro s hs0 hsK
    let S : Finset (Fin (K + 1)) := Finset.univ.filter (fun j => τ j ≤ s)
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩
    let j : Fin (K + 1) := S.max' hSne
    have hj_le : τ j ≤ s := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hj_ne : j ≠ Fin.last K := by
      intro heq
      rw [heq] at hj_le
      exact not_lt_of_ge hj_le hsK
    refine ⟨j.castPred hj_ne, ?_, ?_⟩
    · simpa using hj_le
    · by_contra hge
      have hmem : (j.castPred hj_ne).succ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩
      have hle : (j.castPred hj_ne).succ ≤ j := S.le_max' _ hmem
      have hlt : j < (j.castPred hj_ne).succ := by
        rw [Fin.lt_def]
        simp
      exact not_lt_of_ge hle hlt
  have hdisj : ∀ k₁ k₂ : Fin K, ∀ s : ℝ,
      s ∈ Ico (τ k₁.castSucc) (τ k₁.succ) → s ∈ Ico (τ k₂.castSucc) (τ k₂.succ) → k₁ = k₂ := by
    intro k₁ k₂ s h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : k₁.succ ≤ k₂.castSucc := by
        rw [Fin.le_def]
        exact hlt
      exact not_lt_of_ge ((hτ.monotone hle).trans h2.1) h1.2
    · have hle : k₂.succ ≤ k₁.castSucc := by
        rw [Fin.le_def]
        exact hlt
      exact not_lt_of_ge ((hτ.monotone hle).trans h1.1) h2.2
  classical
  let cell : ℝ → Fin (K + 2) := fun s =>
    if hs0 : s < τ 0 then 0
    else if hsK : s < τ (Fin.last K) then
      (Classical.choose (hcov s (le_of_not_gt hs0) hsK)).castSucc.succ
    else Fin.last (K + 1)
  let ψ : Fin (K + 2) → H :=
    Fin.cases 0 (fun j : Fin (K + 1) =>
      if hj : j = Fin.last K then φTail else φ (j.castPred hj))
  refine ⟨K + 2, cell, ψ, ?_, ?_, ?_⟩
  · intro s₁ s₂ hs
    by_cases h10 : s₁ < τ 0
    · simp [cell, h10]
    · by_cases h20 : s₂ < τ 0
      · exact absurd (lt_of_le_of_lt hs h20) h10
      · by_cases h2K : s₂ < τ (Fin.last K)
        · have h1K : s₁ < τ (Fin.last K) := lt_of_le_of_lt hs h2K
          simp only [cell, h10, h20, h1K, h2K, ↓reduceDIte]
          set k₁ := Classical.choose (hcov s₁ (le_of_not_gt h10) h1K)
          set k₂ := Classical.choose (hcov s₂ (le_of_not_gt h20) h2K)
          have hk₁ := Classical.choose_spec (hcov s₁ (le_of_not_gt h10) h1K)
          have hk₂ := Classical.choose_spec (hcov s₂ (le_of_not_gt h20) h2K)
          suffices k₁ ≤ k₂ by
            rw [Fin.le_def]
            simpa using Fin.le_def.mp this
          by_contra hgt
          have hlt : k₂ < k₁ := lt_of_not_ge hgt
          have hle : k₂.succ ≤ k₁.castSucc := by
            rw [Fin.le_def]
            exact hlt
          have : s₂ < s₁ := lt_of_lt_of_le hk₂.2 ((hτ.monotone hle).trans hk₁.1)
          exact not_lt_of_ge hs this
        · by_cases h1K : s₁ < τ (Fin.last K)
          · simp [cell, h10, h20, h1K, h2K, Fin.le_last]
          · simp [cell, h10, h20, h1K, h2K]
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : ‖ψ 0‖ ^ 2 = 0 := by simp [ψ]
    have hlast : ‖ψ (Fin.last K).succ‖ ^ 2 = ‖φTail‖ ^ 2 := by
      simp only [ψ, Fin.cases_succ, ↓reduceDIte]
    have hmid : ∑ k : Fin K, ‖ψ k.castSucc.succ‖ ^ 2 = ∑ k : Fin K, ‖φ k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hψk : ψ k.castSucc.succ = φ k := by
        simp only [ψ, Fin.cases_succ, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
      rw [hψk]
    rw [h0, zero_add, hlast, hmid]
    simpa [Real.rpow_two] using hnorm
  · intro s
    rw [ha_eq s]
    by_cases hs0 : s < τ 0
    · have hsum : ∑ k : Fin K, (Ico (τ k.castSucc) (τ k.succ)).indicator (fun _ => φ k) s = 0 := by
        refine Finset.sum_eq_zero fun k _ => indicator_of_notMem ?_ _
        intro hm
        exact not_lt_of_ge ((hτ.monotone (Fin.zero_le k.castSucc)).trans hm.1) hs0
      have htail : (Ici (τ (Fin.last K))).indicator (fun _ => φTail) s = 0 := by
        refine indicator_of_notMem ?_ _
        intro hm
        exact not_lt_of_ge ((hτ.monotone (Fin.zero_le _)).trans hm) hs0
      rw [hsum, htail, add_zero]
      simp [cell, ψ, hs0]
    · by_cases hsK : s < τ (Fin.last K)
      · set k₀ := Classical.choose (hcov s (le_of_not_gt hs0) hsK)
        have hk₀ : s ∈ Ico (τ k₀.castSucc) (τ k₀.succ) :=
          Classical.choose_spec (hcov s (le_of_not_gt hs0) hsK)
        have hsum :
            ∑ k : Fin K, (Ico (τ k.castSucc) (τ k.succ)).indicator (fun _ => φ k) s = φ k₀ := by
          rw [Finset.sum_eq_single k₀]
          · exact indicator_of_mem hk₀ _
          · intro k _ hne
            exact indicator_of_notMem (fun hm => hne (hdisj k k₀ s hm hk₀)) _
          · intro habs
            exact absurd (Finset.mem_univ k₀) habs
        have htail : (Ici (τ (Fin.last K))).indicator (fun _ => φTail) s = 0 :=
          indicator_of_notMem (fun hm => not_lt_of_ge hm hsK) _
        rw [hsum, htail, add_zero]
        have hcell : cell s = k₀.castSucc.succ := by simp [cell, hs0, hsK, k₀]
        rw [hcell]
        simp only [ψ, Fin.cases_succ, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]
      · have hsum :
            ∑ k : Fin K, (Ico (τ k.castSucc) (τ k.succ)).indicator (fun _ => φ k) s = 0 := by
          refine Finset.sum_eq_zero fun k _ => indicator_of_notMem ?_ _
          intro hm
          exact hsK (lt_of_lt_of_le hm.2 (hτ.monotone (Fin.le_last k.succ)))
        have htail : (Ici (τ (Fin.last K))).indicator (fun _ => φTail) s = φTail :=
          indicator_of_mem (le_of_not_gt hsK) _
        rw [hsum, htail, zero_add]
        have hcell : cell s = (Fin.last K).succ := by
          simp only [cell, hs0, hsK, ↓reduceDIte]
          rfl
        rw [hcell]
        simp only [ψ, Fin.cases_succ, ↓reduceDIte]

/-- Every `U²(ℝ; H)`-atom has pointwise norm at most `1`. -/
lemma norm_le_one_of_isUPAtom {H : Type*} [NormedAddCommGroup H] {a : ℝ → H}
    (ha : IsUPAtom 2 a) (s : ℝ) : ‖a s‖ ≤ 1 := by
  rcases atom_cell_representation ha with ⟨M, cell, ψ, _, hsum, ha_eq⟩
  rw [ha_eq s]
  have hsq : ‖ψ (cell s)‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖ψ i‖) (Finset.mem_univ (cell s))
  nlinarith [norm_nonneg (ψ (cell s))]

/-- Every `U²(ℝ; H)`-atom has `2`-variation squared at most `4` along any strictly increasing
sequence of sample times. -/
lemma variation_sq_le_four_of_isUPAtom {H : Type*} [NormedAddCommGroup H] {a : ℝ → H}
    (ha : IsUPAtom 2 a) {s : ℕ → ℝ} (hs : StrictMono s) (N : ℕ) :
    ∑ j ∈ Finset.range N, ‖a (s (j + 1)) - a (s j)‖ ^ 2 ≤ 4 := by
  rcases atom_cell_representation ha with ⟨M, cell, ψ, hmono, hsum, ha_eq⟩
  let S : Finset ℕ := (Finset.range N).filter (fun j => cell (s j) < cell (s (j + 1)))
  have hred :
      ∑ j ∈ Finset.range N, ‖a (s (j + 1)) - a (s j)‖ ^ 2 =
        ∑ j ∈ S, ‖ψ (cell (s (j + 1))) - ψ (cell (s j))‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun j => cell (s j) < cell (s (j + 1)))]
    have hzero :
        ∑ j ∈ (Finset.range N).filter (fun j => ¬ cell (s j) < cell (s (j + 1))),
          ‖a (s (j + 1)) - a (s j)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnot : ¬ cell (s j) < cell (s (j + 1)) := (Finset.mem_filter.mp hj).2
      have hle : cell (s j) ≤ cell (s (j + 1)) := hmono (hs (Nat.lt_succ_self j)).le
      have heq : cell (s j) = cell (s (j + 1)) := le_antisymm hle (le_of_not_gt hnot)
      simp [ha_eq, heq]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ => by simp [ha_eq]
  rw [hred]
  have hpt :
      ∑ j ∈ S, ‖ψ (cell (s (j + 1))) - ψ (cell (s j))‖ ^ 2 ≤
        2 * (∑ j ∈ S, ‖ψ (cell (s (j + 1)))‖ ^ 2) +
          2 * (∑ j ∈ S, ‖ψ (cell (s j))‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri : ‖ψ (cell (s (j + 1))) - ψ (cell (s j))‖ ≤
        ‖ψ (cell (s (j + 1)))‖ + ‖ψ (cell (s j))‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (ψ (cell (s (j + 1))) - ψ (cell (s j))),
      sq_nonneg (‖ψ (cell (s (j + 1)))‖ - ‖ψ (cell (s j))‖)]
  have hinjL : Set.InjOn (fun j : ℕ => cell (s j)) (S : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have heq' : cell (s j₁) = cell (s j₂) := heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : cell (s j₁) < cell (s (j₁ + 1)) := (Finset.mem_filter.mp hj₁).2
      have h2 : cell (s (j₁ + 1)) ≤ cell (s j₂) := hmono (hs.monotone hlt)
      rw [heq'] at h1
      exact not_lt_of_ge h2 h1
    · have h1 : cell (s j₂) < cell (s (j₂ + 1)) := (Finset.mem_filter.mp hj₂).2
      have h2 : cell (s (j₂ + 1)) ≤ cell (s j₁) := hmono (hs.monotone hlt)
      rw [← heq'] at h1
      exact not_lt_of_ge h2 h1
  have hinjR : Set.InjOn (fun j : ℕ => cell (s (j + 1))) (S : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have heq' : cell (s (j₁ + 1)) = cell (s (j₂ + 1)) := heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : cell (s (j₁ + 1)) ≤ cell (s j₂) := hmono (hs.monotone hlt)
      have h2 : cell (s j₂) < cell (s (j₂ + 1)) := (Finset.mem_filter.mp hj₂).2
      rw [heq'] at h1
      exact not_lt_of_ge h1 h2
    · have h1 : cell (s (j₂ + 1)) ≤ cell (s j₁) := hmono (hs.monotone hlt)
      have h2 : cell (s j₁) < cell (s (j₁ + 1)) := (Finset.mem_filter.mp hj₁).2
      rw [← heq'] at h1
      exact not_lt_of_ge h1 h2
  have hsumL : ∑ j ∈ S, ‖ψ (cell (s j))‖ ^ 2 ≤ 1 := by
    rw [← Finset.sum_image (f := fun i : Fin M => ‖ψ i‖ ^ 2) hinjL, ← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg ‖ψ i‖
  have hsumR : ∑ j ∈ S, ‖ψ (cell (s (j + 1)))‖ ^ 2 ≤ 1 := by
    rw [← Finset.sum_image (f := fun i : Fin M => ‖ψ i‖ ^ 2) hinjR, ← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg ‖ψ i‖
  linarith

lemma uPNorm_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : ℝ) (u : ℝ → H) : 0 ≤ uPNorm p u := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨c, _, _, rfl⟩
  exact tsum_nonneg fun m => norm_nonneg (c m)

/-- Uniform pointwise bound `‖u s‖ ≤ uPNorm 2 u` for every `u ∈ U²(ℝ; H)`. -/
lemma norm_le_uPNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {u : ℝ → H} (hu : MemUP 2 u) (s : ℝ) : ‖u s‖ ≤ uPNorm 2 u := by
  rcases hu with ⟨c₀, a₀, hd₀⟩
  refine le_csInf ⟨∑' m : ℕ, ‖c₀ m‖, c₀, a₀, hd₀, rfl⟩ ?_
  rintro r ⟨c, a, ⟨hsum, hatom, hhas⟩, rfl⟩
  have htend : Tendsto (fun L : ℕ => ‖∑ m ∈ Finset.range L, c m • a m s‖) atTop (𝓝 ‖u s‖) :=
    ((hhas s).tendsto_sum_nat).norm
  refine le_of_tendsto htend (Eventually.of_forall fun L => ?_)
  calc
    ‖∑ m ∈ Finset.range L, c m • a m s‖
        ≤ ∑ m ∈ Finset.range L, ‖c m • a m s‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range L, ‖c m‖ := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg (c m)) (norm_le_one_of_isUPAtom (hatom m) s)
    _ ≤ ∑' m : ℕ, ‖c m‖ := hsum.sum_le_tsum (Finset.range L) (fun m _ => norm_nonneg (c m))

/-- Hadac–Herr–Koch `2`-variation embedding `V² ⊇ U²`: for any `u ∈ U²(ℝ; H)` and any strictly
increasing sequence `s : ℕ → ℝ`, `∑_{j < N} ‖u(s_{j+1}) - u(s_j)‖² ≤ (2 ‖u‖_{U²})²`. -/
lemma variation_sq_le_four_mul_uPNorm_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {u : ℝ → H} (hu : MemUP 2 u) {s : ℕ → ℝ} (hs : StrictMono s) (N : ℕ) :
    ∑ j ∈ Finset.range N, ‖u (s (j + 1)) - u (s j)‖ ^ 2 ≤ 4 * (uPNorm 2 u) ^ 2 := by
  let D : PiLp 2 (fun _ : Fin N => H) :=
    WithLp.toLp 2 (fun j : Fin N => u (s (j.1 + 1)) - u (s j.1))
  have hD_le : ‖D‖ ≤ 2 * uPNorm 2 u := by
    suffices h : ‖D‖ / 2 ≤ uPNorm 2 u by linarith
    rcases hu with ⟨c₀, a₀, hd₀⟩
    refine le_csInf ⟨∑' m : ℕ, ‖c₀ m‖, c₀, a₀, hd₀, rfl⟩ ?_
    rintro r ⟨c, a, ⟨hsum, hatom, hhas⟩, rfl⟩
    let d : ℕ → PiLp 2 (fun _ : Fin N => H) := fun m =>
      WithLp.toLp 2 (fun j : Fin N => a m (s (j.1 + 1)) - a m (s j.1))
    have hd_norm : ∀ m : ℕ, ‖d m‖ ≤ 2 := by
      intro m
      have hsq : ‖d m‖ ^ 2 ≤ 4 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hfin := Fin.sum_univ_eq_sum_range
          (fun j : ℕ => ‖a m (s (j + 1)) - a m (s j)‖ ^ 2) N
        dsimp [d]
        rw [hfin]
        exact variation_sq_le_four_of_isUPAtom (hatom m) hs N
      nlinarith [norm_nonneg (d m)]
    have hcoord : ∀ j : Fin N,
        Tendsto (fun L : ℕ => (∑ m ∈ Finset.range L, c m • d m) j) atTop (𝓝 (D j)) := by
      intro j
      have hsub := ((hhas (s (j.1 + 1))).sub (hhas (s j.1))).tendsto_sum_nat
      refine hsub.congr fun L => ?_
      simp [d, smul_sub, Finset.sum_sub_distrib]
    have htend_pi : Tendsto (fun L : ℕ => WithLp.ofLp (∑ m ∈ Finset.range L, c m • d m))
        atTop (𝓝 (WithLp.ofLp D)) :=
      tendsto_pi_nhds.mpr hcoord
    have htend : Tendsto (fun L : ℕ => ‖∑ m ∈ Finset.range L, c m • d m‖) atTop (𝓝 ‖D‖) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin N => H)).tendsto _).comp htend_pi |>.norm
    have hbound : ‖D‖ ≤ 2 * ∑' m : ℕ, ‖c m‖ := by
      refine le_of_tendsto htend (Eventually.of_forall fun L => ?_)
      calc
        ‖∑ m ∈ Finset.range L, c m • d m‖
            ≤ ∑ m ∈ Finset.range L, ‖c m • d m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range L, ‖c m‖ * 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hd_norm m) (norm_nonneg (c m))
        _ = 2 * ∑ m ∈ Finset.range L, ‖c m‖ := by
          rw [← Finset.sum_mul, mul_comm]
        _ ≤ 2 * ∑' m : ℕ, ‖c m‖ :=
          mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum (Finset.range L) (fun m _ => norm_nonneg (c m))) (by norm_num)
    linarith
  have hD_sq : ‖D‖ ^ 2 = ∑ j ∈ Finset.range N, ‖u (s (j + 1)) - u (s j)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ‖u (s (j + 1)) - u (s j)‖ ^ 2) N
  rw [← hD_sq]
  nlinarith [norm_nonneg D, uPNorm_nonneg 2 u]

/-- A half-open indicator `1_{[t₀, t₁)} φ` with `t₀ < t₁` and `‖φ‖ = 1` is a `U²(ℝ; H)`-atom. -/
lemma isUPAtom_indicator_Ico {H : Type*} [NormedAddCommGroup H]
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {φ : H} (hφ : ‖φ‖ = 1) :
    IsUPAtom 2 (fun s : ℝ => (Ico t₀ t₁).indicator (fun _ => φ) s) := by
  refine ⟨1, ![t₀, t₁], fun _ => φ, 0, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simpa using ht
    · exact absurd hij (not_lt_of_ge (by simp))
    · exact absurd hij (lt_irrefl _)
  · simp [hφ]
  · intro s
    simp

/-- Single-atom membership and norm bound `‖a‖_{U²} ≤ 1`. -/
lemma memUP_and_uPNorm_le_one_of_atom {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {a₀ : ℝ → H} (ha₀ : IsUPAtom 2 a₀) :
    MemUP 2 a₀ ∧ uPNorm 2 a₀ ≤ 1 := by
  let c : ℕ → ℂ := fun m => if m = 0 then 1 else 0
  let a : ℕ → ℝ → H := fun _ => a₀
  have hsum : Summable (fun m : ℕ => ‖c m‖) :=
    summable_of_ne_finset_zero (s := {0}) (fun m hm => by
      have : m ≠ 0 := by simpa using hm
      simp [c, this])
  have hhas : ∀ s : ℝ, HasSum (fun m : ℕ => c m • a m s) (a₀ s) := by
    intro s
    have h0 : c 0 • a 0 s = a₀ s := by simp [c, a]
    rw [← h0]
    exact hasSum_single 0 fun m hm => by simp [c, hm]
  have hdec' : IsUPDecomposition 2 a₀ c a := ⟨hsum, fun _ => ha₀, hhas⟩
  refine ⟨⟨c, a, hdec'⟩, ?_⟩
  have htsum : ∑' m : ℕ, ‖c m‖ = 1 := by
    rw [tsum_eq_single 0 (fun m hm => by simp [c, hm])]
    simp [c]
  refine csInf_le ⟨0, by rintro r ⟨c', _, _, rfl⟩; exact tsum_nonneg fun m => norm_nonneg _⟩ ?_
  exact ⟨c, a, hdec', htsum.symm⟩

/-- Two-atom linear combination membership and norm bound `‖c₀ a₀ + c₁ a₁‖_{U²} ≤ ‖c₀‖ + ‖c₁‖`. -/
lemma memUP_and_uPNorm_le_of_two_atoms {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c₀ c₁ : ℂ) {a₀ a₁ : ℝ → H} (ha₀ : IsUPAtom 2 a₀) (ha₁ : IsUPAtom 2 a₁) :
    MemUP 2 (fun s : ℝ => c₀ • a₀ s + c₁ • a₁ s) ∧
      uPNorm 2 (fun s : ℝ => c₀ • a₀ s + c₁ • a₁ s) ≤ ‖c₀‖ + ‖c₁‖ := by
  let c : ℕ → ℂ := fun m => if m = 0 then c₀ else if m = 1 then c₁ else 0
  let a : ℕ → ℝ → H := fun m => if m = 0 then a₀ else a₁
  have hsupp : ∀ m : ℕ, m ∉ ({0, 1} : Finset ℕ) → c m = 0 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [c, hm.1, hm.2]
  have hsum : Summable (fun m : ℕ => ‖c m‖) :=
    summable_of_ne_finset_zero (s := {0, 1}) fun m hm => by simp [hsupp m hm]
  have hatom : ∀ m : ℕ, IsUPAtom 2 (a m) := by
    intro m
    by_cases hm : m = 0 <;> simp [a, hm, ha₀, ha₁]
  have hhas : ∀ s : ℝ, HasSum (fun m : ℕ => c m • a m s) (c₀ • a₀ s + c₁ • a₁ s) := by
    intro s
    have hval : ∑ m ∈ ({0, 1} : Finset ℕ), c m • a m s = c₀ • a₀ s + c₁ • a₁ s := by
      simp [c, a]
    rw [← hval]
    exact hasSum_sum_of_ne_finset_zero fun m hm => by simp [hsupp m hm]
  have hdec : IsUPDecomposition 2 (fun s : ℝ => c₀ • a₀ s + c₁ • a₁ s) c a := ⟨hsum, hatom, hhas⟩
  refine ⟨⟨c, a, hdec⟩, ?_⟩
  have htsum : ∑' m : ℕ, ‖c m‖ = ‖c₀‖ + ‖c₁‖ := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun m hm => by simp [hsupp m hm])]
    simp [c]
  refine csInf_le ⟨0, by rintro r ⟨c', _, _, rfl⟩; exact tsum_nonneg fun m => norm_nonneg _⟩ ?_
  exact ⟨c, a, hdec, htsum.symm⟩

/-- Pointwise positive real part `x ↦ (max (g x).re 0 : ℂ)` preserves `L²` membership. -/
lemma memLp_posRealPart {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ 2 μ) :
    MemLp (fun x : α => ((max (g x).re 0 : ℝ) : ℂ)) 2 μ := by
  have hcont : Continuous (fun z : ℂ => ((max z.re 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.max continuous_const)
  refine MemLp.mono (Lp.memLp g)
    (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)) ?_
  refine ae_of_all _ fun x => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (Complex.re_le_norm (g x)) (norm_nonneg (g x))

/-- Canonical `L²` positive real part representative. -/
def posRealPartL2 {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_posRealPart g).toLp _

lemma isPosRealPartL2_posRealPartL2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℂ 2 μ) : IsPosRealPartL2 g (posRealPartL2 g) :=
  (memLp_posRealPart g).coeFn_toLp

/-- `L²` norm squared as a Bochner integral of `‖f x‖²`. -/
lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : α, ‖f x‖ ^ 2 ∂μ := by
  have h := congr_arg RCLike.re (L2.inner_def (𝕜 := ℂ) f f)
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) f] at h
  have hint : Integrable (fun x : α => inner ℂ (f x) (f x)) μ := L2.integrable_inner f f
  rw [h, ← integral_re hint]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) (f x)]

/-- `L²` Cauchy–Schwarz in norm form: `∫ ‖f x‖ ‖g x‖ ≤ ‖f‖ ‖g‖`. -/
lemma integral_norm_mul_le_lp_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : ∫ x : α, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hmf : MemLp (fun x : α => ((‖f x‖ : ℝ) : ℂ)) 2 μ :=
    MemLp.mono (Lp.memLp f)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm)
      (ae_of_all μ fun x => by simp)
  have hmg : MemLp (fun x : α => ((‖g x‖ : ℝ) : ℂ)) 2 μ :=
    MemLp.mono (Lp.memLp g)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).norm)
      (ae_of_all μ fun x => by simp)
  let F : Lp ℂ 2 μ := hmf.toLp _
  let G : Lp ℂ 2 μ := hmg.toLp _
  have hFnorm : ‖F‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
    filter_upwards [hmf.coeFn_toLp] with x hx
    rw [hx, Complex.norm_real, norm_norm]
  have hGnorm : ‖G‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
    filter_upwards [hmg.coeFn_toLp] with x hx
    rw [hx, Complex.norm_real, norm_norm]
  have hEq : ∫ x : α, ‖f x‖ * ‖g x‖ ∂μ = RCLike.re (inner ℂ F G) := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner F G)]
    refine integral_congr_ae ?_
    filter_upwards [hmf.coeFn_toLp, hmg.coeFn_toLp] with x hx hy
    change ‖f x‖ * ‖g x‖ = (inner ℂ (F x) (G x)).re
    rw [hx, hy]
    simp [mul_comm]
  rw [hEq, ← hFnorm, ← hGnorm]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm F G)

/-! ## Section 3: Disproof of `HasSpatialFourierPosBound` -/

/-- Squared step of the modulated positive cosine curve `α ↦ e^{i α} (cos α)⁺`. -/
def cosPosStepSq (α β : ℝ) : ℝ :=
  ‖cexp (I * ↑(α + β)) * ↑(max (Real.cos (α + β)) 0) -
    cexp (I * ↑α) * ↑(max (Real.cos α) 0)‖ ^ 2

lemma cosPosStepSq_nonneg (α β : ℝ) : 0 ≤ cosPosStepSq α β :=
  sq_nonneg _

/-- Whenever `cos β ≤ 0` and `1/2 ≤ sin β`, a single step of angle `β` bounds both endpoints
from below via its real and imaginary parts after factoring out `e^{i γ}`. -/
lemma cosPosStepSq_lower (γ β : ℝ) (hcos : Real.cos β ≤ 0) (hsin : 1 / 2 ≤ Real.sin β) :
    (max (Real.cos γ) 0) ^ 2 ≤ cosPosStepSq γ β ∧
      (1 / 4 : ℝ) * (max (Real.cos (γ + β)) 0) ^ 2 ≤ cosPosStepSq γ β := by
  set a : ℝ := max (Real.cos γ) 0
  set b : ℝ := max (Real.cos (γ + β)) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  let z : ℂ := cexp (I * ↑β) * ↑b - ↑a
  have hnorm :
      ‖cexp (I * ↑(γ + β)) * ↑b - cexp (I * ↑γ) * ↑a‖ = ‖z‖ := by
    have hfac : cexp (I * ↑(γ + β)) * ↑b - cexp (I * ↑γ) * ↑a = cexp (I * ↑γ) * z := by
      simp only [z, mul_sub, ← mul_assoc, ← Complex.exp_add]
      congr 3
      push_cast
      ring
    rw [hfac, norm_mul, mul_comm I (↑γ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre : z.re = Real.cos β * b - a := by
    change (cexp (I * ↑β) * ↑b - ↑a).re = _
    rw [mul_comm I (↑β : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : z.im = Real.sin β * b := by
    change (cexp (I * ↑β) * ↑b - ↑a).im = _
    rw [mul_comm I (↑β : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have ha_le : a ≤ ‖z‖ := by
    have h1 : a ≤ -z.re := by
      rw [hre]
      nlinarith
    exact h1.trans ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z))
  have hb_le : (1 / 2 : ℝ) * b ≤ ‖z‖ := by
    have h1 : (1 / 2 : ℝ) * b ≤ z.im := by
      rw [him]
      nlinarith
    exact h1.trans ((le_abs_self z.im).trans (Complex.abs_im_le_norm z))
  unfold cosPosStepSq
  rw [hnorm]
  constructor
  · nlinarith
  · nlinarith

/-- Uniform three-point positive cosine lower bound for any step `β ∈ [2π/3, 3π/4]`. -/
lemma three_point_cos_lower (α β : ℝ) (hcos : Real.cos β ≤ -1 / 2) (hsin : 1 / 2 ≤ Real.sin β) :
    1 / 8 ≤ Real.cos α ∨ 1 / 8 ≤ Real.cos (α + β) ∨ 1 / 8 ≤ Real.cos (α + 2 * β) := by
  let θ : ℝ := α + β
  have hsum : Real.cos (θ - β) + Real.cos (θ + β) = 2 * Real.cos θ * Real.cos β := by
    rw [Real.cos_sub θ β, Real.cos_add θ β]
    ring
  have hdiff : Real.cos (θ - β) - Real.cos (θ + β) = 2 * Real.sin θ * Real.sin β := by
    rw [Real.cos_sub θ β, Real.cos_add θ β]
    ring
  have hgoal : 1 / 8 ≤ Real.cos (θ - β) ∨ 1 / 8 ≤ Real.cos θ ∨ 1 / 8 ≤ Real.cos (θ + β) := by
    by_cases h1 : 1 / 4 ≤ Real.cos θ
    · exact Or.inr (Or.inl (by linarith))
    · by_cases h2 : Real.cos θ ≤ -1 / 4
      · have hpos : 1 / 4 ≤ Real.cos (θ - β) + Real.cos (θ + β) := by
          rw [hsum]
          nlinarith
        by_cases h3 : 1 / 8 ≤ Real.cos (θ - β)
        · exact Or.inl h3
        · exact Or.inr (Or.inr (by linarith))
      · have hsq : (9 / 16 : ℝ) < Real.sin θ ^ 2 := by
          have hid := Real.sin_sq_add_cos_sq θ
          nlinarith
        have hsum_lb : -1 / 2 ≤ Real.cos (θ - β) + Real.cos (θ + β) := by
          have hc1 : -1 ≤ Real.cos β := Real.neg_one_le_cos β
          have hc2 : Real.cos β ≤ 1 := Real.cos_le_one β
          rw [hsum]
          by_cases hθ0 : 0 ≤ Real.cos θ <;> nlinarith
        by_cases hs0 : 0 ≤ Real.sin θ
        · have hs : 3 / 4 < Real.sin θ := by nlinarith
          have hd : 3 / 4 ≤ Real.cos (θ - β) - Real.cos (θ + β) := by nlinarith
          exact Or.inl (by linarith)
        · have hs : Real.sin θ < -3 / 4 := by nlinarith
          have hd : Real.cos (θ - β) - Real.cos (θ + β) ≤ -3 / 4 := by nlinarith
          exact Or.inr (Or.inr (by linarith))
  have h1 : θ - β = α := by dsimp [θ]; ring
  have h2 : θ + β = α + 2 * β := by dsimp [θ]; ring
  rwa [h1, h2] at hgoal

/-- For `ξ ∈ [82/100, 83/100]` and `β = π ξ²`, every consecutive pair of steps is `≥ 1/256`. -/
lemma two_step_cosPosStepSq_ge (α r : ℝ) (hr : r ∈ Icc (82 / 100 : ℝ) (83 / 100)) :
    (1 / 256 : ℝ) ≤ cosPosStepSq α (π * r ^ 2) + cosPosStepSq (α + π * r ^ 2) (π * r ^ 2) := by
  set β : ℝ := π * r ^ 2
  have hβ1 : 2 * π / 3 ≤ β := by
    have hr2 : (2 / 3 : ℝ) ≤ r ^ 2 := by nlinarith [hr.1]
    dsimp [β]
    nlinarith [Real.pi_pos]
  have hβ2 : β ≤ 3 * π / 4 := by
    have hr2 : r ^ 2 ≤ (3 / 4 : ℝ) := by nlinarith [hr.1, hr.2]
    dsimp [β]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos β ≤ -1 / 2 := by
    have hle : Real.cos β ≤ Real.cos (2 * π / 3) :=
      Real.antitoneOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hβ1
    have hval : Real.cos (2 * π / 3) = -1 / 2 := by
      have heq : (2 * π / 3 : ℝ) = π - π / 3 := by ring
      rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    linarith
  have hsin : 1 / 2 ≤ Real.sin β := by
    have hsub : Real.sin β = Real.sin (π - β) := (Real.sin_pi_sub β).symm
    have hval : Real.sin (π / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hmono : Real.sin (π / 4) ≤ Real.sin (π - β) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hA := cosPosStepSq_lower α β (by linarith) hsin
  have hB := cosPosStepSq_lower (α + β) β (by linarith) hsin
  have hA0 : 0 ≤ cosPosStepSq α β := cosPosStepSq_nonneg α β
  have hB0 : 0 ≤ cosPosStepSq (α + β) β := cosPosStepSq_nonneg (α + β) β
  have heq2 : α + β + β = α + 2 * β := by ring
  rw [heq2] at hB
  rcases three_point_cos_lower α β hcos hsin with hc | hc | hc
  · have hm : (1 / 8 : ℝ) ≤ max (Real.cos α) 0 := hc.trans (le_max_left _ _)
    nlinarith [hA.1]
  · have hm : (1 / 8 : ℝ) ≤ max (Real.cos (α + β)) 0 := hc.trans (le_max_left _ _)
    nlinarith [hA.2]
  · have hm : (1 / 8 : ℝ) ≤ max (Real.cos (α + 2 * β)) 0 := hc.trans (le_max_left _ _)
    nlinarith [hB.2]

/-- Frequency-localized unit vector `φ̂(ξ) = √2 · 1_{[1/2, 1]}(ξ 0)`. -/
def bandHatFun (ξ : Fin 1 → ℝ) : ℂ :=
  (Icc (1 / 2 : ℝ) 1).indicator (fun _ => ((Real.sqrt 2 : ℝ) : ℂ)) (ξ 0)

lemma memLp_bandHatFun : MemLp bandHatFun 2 volume := by
  have hfin : volume (Icc (1 / 2 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hm1 : MemLp ((Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ => ((Real.sqrt 2 : ℝ) : ℂ)))
      2 volume :=
    memLp_indicator_const 2 measurableSet_Icc ((Real.sqrt 2 : ℝ) : ℂ) (Or.inr hfin)
  exact hm1.comp_measurePreserving mp_equivSpatial1

lemma norm_bandHat_toLp : ‖memLp_bandHatFun.toLp bandHatFun‖ = 1 := by
  have hsq : ‖memLp_bandHatFun.toLp bandHatFun‖ ^ 2 = 1 := by
    rw [lp_norm_sq_eq_integral]
    have hcongr :
        ∫ ξ : Fin 1 → ℝ, ‖(memLp_bandHatFun.toLp bandHatFun) ξ‖ ^ 2 =
          ∫ ξ : Fin 1 → ℝ, (Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ)) (ξ 0) := by
      refine integral_congr_ae ?_
      filter_upwards [memLp_bandHatFun.coeFn_toLp] with ξ hξ
      change ‖(memLp_bandHatFun.toLp bandHatFun) ξ‖ ^ 2 =
        (Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ)) (ξ 0)
      rw [hξ]
      unfold bandHatFun
      by_cases hmem : ξ 0 ∈ Icc (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, norm_zero]
        norm_num
    rw [hcongr]
    have hchg := mp_equivSpatial1.integral_comp equivSpatial1.measurableEmbedding
      ((Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ)))
    have hval : ∫ r : ℝ, (Icc (1 / 2 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ)) r = 1 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
        (by norm_num)]
      norm_num
    exact hchg.trans hval
  nlinarith [norm_nonneg (memLp_bandHatFun.toLp bandHatFun)]

/-- The spatial Fourier positive-part operator is NOT bounded on `U_Δ²(ℝ; L²(ℝ; ℂ))`. -/
theorem not_hasSpatialFourierPosBound :
    ¬ HasSpatialFourierPosBound spatialFT schrodGroup 2 := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (51200 * C ^ 2 + 1))
  have hM_gt : 51200 * C ^ 2 + 1 < (M : ℝ) := (le_max_right _ _).trans_lt hM
  let phiHat : SpatialL2 1 := memLp_bandHatFun.toLp bandHatFun
  let φ : SpatialL2 1 := spatialFT.symm phiHat
  have hφ_norm : ‖φ‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_bandHat_toLp
  let T : ℝ := 2 * (M : ℝ) + 1
  have hT_pos : 0 < T := by positivity
  let u : ℝ → SpatialL2 1 := fun t => (Ico (0 : ℝ) T).indicator (fun _ => schrodGroup t φ) t
  have hu_pull : (fun t : ℝ => schrodGroup (-t) (u t)) =
      fun t : ℝ => (Ico (0 : ℝ) T).indicator (fun _ => φ) t := by
    ext t
    by_cases ht : t ∈ Ico (0 : ℝ) T
    · simp [u, indicator_of_mem ht, schrodGroup_neg_apply]
    · simp [u, indicator_of_notMem ht]
  have hu_atom : IsUPAtom 2 (fun t : ℝ => schrodGroup (-t) (u t)) := by
    rw [hu_pull]
    exact isUPAtom_indicator_Ico hT_pos hφ_norm
  obtain ⟨hu_mem, hu_norm⟩ := memUP_and_uPNorm_le_one_of_atom hu_atom
  let w : ℝ → SpatialL2 1 := fun t => posRealPartL2 (spatialFT (u t))
  have hw_pos : ∀ t : ℝ, IsPosRealPartL2 (spatialFT (u t)) (w t) :=
    fun t => isPosRealPartL2_posRealPartL2 _
  obtain ⟨hv_mem, hv_norm⟩ := hbound u w hu_mem hw_pos
  let g : ℝ → SpatialL2 1 := fun t => schrodGroup (-t) (spatialFT.symm (w t))
  have hg_norm : uPNorm 2 g ≤ C := by
    calc
      uPNorm 2 g = uDeltaPNorm schrodGroup 2 (fun t => spatialFT.symm (w t)) := rfl
      _ ≤ C * uDeltaPNorm schrodGroup 2 u := hv_norm
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hu_norm hC
      _ = C := mul_one C
  let s : ℕ → ℝ := fun k => (k : ℝ) / (4 * π)
  have hs_mono : StrictMono s := fun i j hij =>
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
  have hvar_ub : ∑ k ∈ Finset.range (2 * M), ‖g (s (k + 1)) - g (s k)‖ ^ 2 ≤ 4 * C ^ 2 := by
    have h1 := variation_sq_le_four_mul_uPNorm_sq hv_mem hs_mono (2 * M)
    have h2 : (uPNorm 2 g) ^ 2 ≤ C ^ 2 := by nlinarith [uPNorm_nonneg 2 g]
    exact h1.trans (by nlinarith)
  have hs_mem : ∀ k : ℕ, k ≤ 2 * M → s k ∈ Ico (0 : ℝ) T := by
    intro k hk
    refine ⟨by dsimp [s]; positivity, ?_⟩
    have hk' : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk
    have hpi : (1 : ℝ) ≤ 4 * π := by linarith [Real.two_le_pi]
    have hle : (k : ℝ) / (4 * π) ≤ (k : ℝ) := div_le_self (Nat.cast_nonneg k) hpi
    dsimp [s, T]
    linarith
  have hg_ae : ∀ k : ℕ, k ≤ 2 * M →
      ∀ᵐ ξ : Fin 1 → ℝ ∂volume,
        ξ 0 ∈ Icc (1 / 2 : ℝ) 1 →
          spatialFT (g (s k)) ξ =
            ((Real.sqrt 2 : ℝ) : ℂ) *
              (cexp (I * ↑((k : ℝ) * (π * (ξ 0) ^ 2))) *
                ↑(max (Real.cos ((k : ℝ) * (π * (ξ 0) ^ 2))) 0)) := by
    intro k hk
    have hu_eq : u (s k) = schrodGroup (s k) φ := indicator_of_mem (hs_mem k hk) _
    have hphi_eq : spatialFT φ = phiHat := spatialFT.apply_symm_apply phiHat
    have hw_eq : spatialFT (spatialFT.symm (w (s k))) = w (s k) :=
      spatialFT.apply_symm_apply _
    filter_upwards [isSchrodingerPropagator_schrodGroup (-s k) (spatialFT.symm (w (s k))),
      hw_pos (s k), isSchrodingerPropagator_schrodGroup (s k) φ,
      memLp_bandHatFun.coeFn_toLp] with ξ h1 h2 h3 h4 hmem
    simp only [Fin.sum_univ_one] at h1 h3
    change spatialFT (schrodGroup (-s k) (spatialFT.symm (w (s k)))) ξ = _
    rw [h1, hw_eq, h2, hu_eq, h3, hphi_eq, h4]
    have hband : bandHatFun ξ = ((Real.sqrt 2 : ℝ) : ℂ) := indicator_of_mem hmem _
    rw [hband]
    have hph_neg : -4 * (↑π : ℂ) ^ 2 * I * ↑(s k) * ↑(ξ 0 ^ 2) =
        ((-((k : ℝ) * (π * ξ 0 ^ 2)) : ℝ) : ℂ) * I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp [s]
      push_cast
      field_simp [hpi]
    have hph_pos : -4 * (↑π : ℂ) ^ 2 * I * ↑(-s k) * ↑(ξ 0 ^ 2) =
        I * ↑((k : ℝ) * (π * ξ 0 ^ 2)) := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp [s]
      push_cast
      field_simp [hpi]
    rw [hph_neg, hph_pos]
    have hre : (cexp (((-((k : ℝ) * (π * ξ 0 ^ 2)) : ℝ) : ℂ) * I) *
        ((Real.sqrt 2 : ℝ) : ℂ)).re =
        Real.sqrt 2 * Real.cos ((k : ℝ) * (π * ξ 0 ^ 2)) := by
      set α : ℝ := (k : ℝ) * (π * ξ 0 ^ 2)
      rw [Complex.exp_mul_I]
      simp [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, mul_comm]
    have hmax : max (Real.sqrt 2 * Real.cos ((k : ℝ) * (π * ξ 0 ^ 2))) 0 =
        Real.sqrt 2 * max (Real.cos ((k : ℝ) * (π * ξ 0 ^ 2))) 0 := by
      simpa using (mul_max_of_nonneg (Real.cos ((k : ℝ) * (π * ξ 0 ^ 2))) 0
        (Real.sqrt_nonneg 2)).symm
    rw [hre, hmax]
    push_cast
    ring
  let J : Set (Fin 1 → ℝ) := equivSpatial1 ⁻¹' Icc (82 / 100 : ℝ) (83 / 100)
  have hJ_meas : MeasurableSet J := measurableSet_Icc.preimage equivSpatial1.measurable
  have hJ_vol : volume.real J = 1 / 100 := by
    rw [Measure.real_def]
    change (volume (equivSpatial1 ⁻¹' Icc (82 / 100 : ℝ) (83 / 100))).toReal = 1 / 100
    rw [mp_equivSpatial1.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hstep_lb : ∀ k : ℕ, k < 2 * M →
      ∫ ξ in J, (2 : ℝ) * cosPosStepSq ((k : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2) ≤
        ‖g (s (k + 1)) - g (s k)‖ ^ 2 := by
    intro k hk
    let diff : SpatialL2 1 := spatialFT (g (s (k + 1)) - g (s k))
    have hiso : ‖g (s (k + 1)) - g (s k)‖ ^ 2 = ‖diff‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    rw [hiso, lp_norm_sq_eq_integral]
    have hint : Integrable (fun ξ : Fin 1 → ℝ => ‖diff ξ‖ ^ 2) volume := by
      have h := (L2.integrable_inner (𝕜 := ℂ) diff diff).re
      refine h.congr (ae_of_all volume fun ξ => ?_)
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (diff ξ)
    have hle_set : ∫ ξ in J, ‖diff ξ‖ ^ 2 ≤ ∫ ξ : Fin 1 → ℝ, ‖diff ξ‖ ^ 2 :=
      setIntegral_le_integral hint (ae_of_all _ fun ξ => sq_nonneg _)
    have heq_set :
        ∫ ξ in J, (2 : ℝ) * cosPosStepSq ((k : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2) =
          ∫ ξ in J, ‖diff ξ‖ ^ 2 := by
      refine setIntegral_congr_ae hJ_meas ?_
      have hsub : diff = spatialFT (g (s (k + 1))) - spatialFT (g (s k)) := map_sub _ _ _
      filter_upwards [hsub ▸ Lp.coeFn_sub (spatialFT (g (s (k + 1)))) (spatialFT (g (s k))),
        hg_ae (k + 1) (Nat.succ_le_of_lt hk), hg_ae k (le_of_lt hk)] with ξ h0 h1 h2 hξJ
      have hmem : ξ 0 ∈ Icc (1 / 2 : ℝ) 1 := by
        change ξ 0 ∈ Icc (82 / 100 : ℝ) (83 / 100) at hξJ
        exact ⟨by linarith [hξJ.1], by linarith [hξJ.2]⟩
      simp only [Pi.sub_apply] at h0
      rw [h0, h1 hmem, h2 hmem, ← mul_sub, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
      congr 1
      unfold cosPosStepSq
      have hadd : ((k + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2) =
          (k : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2 := by
        push_cast
        ring
      rw [hadd]
    exact heq_set.trans_le hle_set
  have hpair_lb : ∀ m : ℕ, m < M →
      (1 / 12800 : ℝ) ≤
        ‖g (s (2 * m + 1)) - g (s (2 * m))‖ ^ 2 +
          ‖g (s (2 * m + 2)) - g (s (2 * m + 1))‖ ^ 2 := by
    intro m hm
    have hcont1 : Continuous (fun ξ : Fin 1 → ℝ =>
        (2 : ℝ) * cosPosStepSq (((2 * m : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2)) := by
      unfold cosPosStepSq
      fun_prop
    have hcont2 : Continuous (fun ξ : Fin 1 → ℝ =>
        (2 : ℝ) * cosPosStepSq (((2 * m + 1 : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2)) := by
      unfold cosPosStepSq
      fun_prop
    have hJ_fin : volume J < ⊤ := by
      change volume (equivSpatial1 ⁻¹' Icc (82 / 100 : ℝ) (83 / 100)) < ⊤
      rw [mp_equivSpatial1.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hJ_int1 : IntegrableOn (fun ξ : Fin 1 → ℝ =>
        (2 : ℝ) * cosPosStepSq (((2 * m : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2)) J := by
      have hbdd : ∀ ξ ∈ J,
          ‖(2 : ℝ) * cosPosStepSq (((2 * m : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2)‖ ≤ 8 := by
        intro ξ _
        have hle :
            ‖cexp (I * ↑(((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) *
                ↑(max (Real.cos (((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) 0) -
              cexp (I * ↑(((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2))) *
                ↑(max (Real.cos (((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2))) 0)‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          have hb1 : max (Real.cos (((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) 0 ≤ 1 :=
            max_le (Real.cos_le_one _) (by norm_num)
          have hb2 : max (Real.cos (((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2))) 0 ≤ 1 :=
            max_le (Real.cos_le_one _) (by norm_num)
          simp only [norm_mul, mul_comm I _, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
          linarith
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (cosPosStepSq_nonneg _ _))]
        unfold cosPosStepSq
        nlinarith [norm_nonneg
          (cexp (I * ↑(((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) *
              ↑(max (Real.cos (((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) 0) -
            cexp (I * ↑(((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2))) *
              ↑(max (Real.cos (((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2))) 0))]
      exact IntegrableOn.of_bound hJ_fin hcont1.aestronglyMeasurable 8
        ((ae_restrict_iff' hJ_meas).mpr (ae_of_all _ hbdd))
    have hJ_int2 : IntegrableOn (fun ξ : Fin 1 → ℝ =>
        (2 : ℝ) * cosPosStepSq (((2 * m + 1 : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2)) J := by
      have hbdd : ∀ ξ ∈ J,
          ‖(2 : ℝ) *
            cosPosStepSq (((2 * m + 1 : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2)‖ ≤ 8 := by
        intro ξ _
        have hle :
            ‖cexp (I * ↑(((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) *
                ↑(max (Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) 0) -
              cexp (I * ↑(((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2))) *
                ↑(max (Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2))) 0)‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          have hb1 : max (Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) 0 ≤ 1 :=
            max_le (Real.cos_le_one _) (by norm_num)
          have hb2 : max (Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2))) 0 ≤ 1 :=
            max_le (Real.cos_le_one _) (by norm_num)
          simp only [norm_mul, mul_comm I _, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
          linarith
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (cosPosStepSq_nonneg _ _))]
        unfold cosPosStepSq
        nlinarith [norm_nonneg
          (cexp (I * ↑(((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) *
              ↑(max (Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2)) 0) -
            cexp (I * ↑(((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2))) *
              ↑(max (Real.cos (((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2))) 0))]
      exact IntegrableOn.of_bound hJ_fin hcont2.aestronglyMeasurable 8
        ((ae_restrict_iff' hJ_meas).mpr (ae_of_all _ hbdd))
    have h1 := hstep_lb (2 * m) (by omega)
    have h2 := hstep_lb (2 * m + 1) (by omega)
    have hconst_int : IntegrableOn (fun _ : Fin 1 → ℝ => (1 / 128 : ℝ)) J :=
      integrableOn_const hJ_fin.ne
    have hint_lb :
        (1 / 12800 : ℝ) ≤
          ∫ ξ in J,
            ((2 : ℝ) * cosPosStepSq (((2 * m : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2) +
              (2 : ℝ) *
                cosPosStepSq (((2 * m + 1 : ℕ) : ℝ) * (π * (ξ 0) ^ 2)) (π * (ξ 0) ^ 2)) := by
      have hcval : ∫ _ in J, (1 / 128 : ℝ) = 1 / 12800 := by
        rw [setIntegral_const, hJ_vol]
        norm_num
      rw [← hcval]
      refine setIntegral_mono_on hconst_int (hJ_int1.add hJ_int2) hJ_meas fun ξ hξJ => ?_
      have hadd : ((2 * m + 1 : ℕ) : ℝ) * (π * ξ 0 ^ 2) =
          ((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2) + π * ξ 0 ^ 2 := by
        push_cast
        ring
      rw [hadd]
      have htwo := two_step_cosPosStepSq_ge (((2 * m : ℕ) : ℝ) * (π * ξ 0 ^ 2)) (ξ 0) hξJ
      linarith
    rw [integral_add hJ_int1 hJ_int2] at hint_lb
    linarith
  have hsum_split : ∀ n : ℕ,
      ∑ k ∈ Finset.range (2 * n), ‖g (s (k + 1)) - g (s k)‖ ^ 2 =
        ∑ m ∈ Finset.range n,
          (‖g (s (2 * m + 1)) - g (s (2 * m))‖ ^ 2 +
            ‖g (s (2 * m + 2)) - g (s (2 * m + 1))‖ ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
  have hvar_lb : (M : ℝ) / 12800 ≤ ∑ k ∈ Finset.range (2 * M), ‖g (s (k + 1)) - g (s k)‖ ^ 2 := by
    rw [hsum_split M]
    calc
      (M : ℝ) / 12800 = ∑ _m ∈ Finset.range M, (1 / 12800 : ℝ) := by
        simp [div_eq_mul_inv]
      _ ≤ ∑ m ∈ Finset.range M,
          (‖g (s (2 * m + 1)) - g (s (2 * m))‖ ^ 2 +
            ‖g (s (2 * m + 2)) - g (s (2 * m + 1))‖ ^ 2) :=
        Finset.sum_le_sum fun m hm => hpair_lb m (Finset.mem_range.mp hm)
  linarith

/-! ## Section 4: Disproof of `HasSpacetimeFourierPosBound` -/

/-- Complex dispersion factor `z(t) = 1 + 4π i t` of the free Schrödinger Gaussian. -/
def dispFactor (t : ℝ) : ℂ :=
  1 + 4 * ↑π * I * ↑t

lemma dispFactor_re (t : ℝ) : (dispFactor t).re = 1 := by
  have h : dispFactor t = 1 + ↑(4 * π * t) * I := by
    unfold dispFactor
    push_cast
    ring
  simp [h]

lemma dispFactor_im (t : ℝ) : (dispFactor t).im = 4 * π * t := by
  have h : dispFactor t = 1 + ↑(4 * π * t) * I := by
    unfold dispFactor
    push_cast
    ring
  simp [h]

lemma dispFactor_normSq (t : ℝ) : Complex.normSq (dispFactor t) = 1 + 16 * π ^ 2 * t ^ 2 := by
  rw [Complex.normSq_apply, dispFactor_re, dispFactor_im]
  ring

lemma dispFactor_normSq_ge_one (t : ℝ) : 1 ≤ Complex.normSq (dispFactor t) := by
  rw [dispFactor_normSq]
  nlinarith [sq_nonneg (π * t)]

lemma dispFactor_ne_zero (t : ℝ) : dispFactor t ≠ 0 := by
  intro h
  have := dispFactor_re t
  rw [h, Complex.zero_re] at this
  norm_num at this

lemma inv_dispFactor_re (t : ℝ) :
    ((dispFactor t)⁻¹).re = 1 / (1 + 16 * π ^ 2 * t ^ 2) := by
  rw [Complex.inv_re, dispFactor_re, dispFactor_normSq]

lemma inv_dispFactor_re_pos (t : ℝ) : 0 < ((dispFactor t)⁻¹).re := by
  rw [inv_dispFactor_re]
  positivity

lemma norm_inv_sqrt_dispFactor_le_one (t : ℝ) :
    ‖((dispFactor t) ^ (1 / 2 : ℂ))⁻¹‖ ≤ 1 := by
  have hnorm_ge : 1 ≤ ‖dispFactor t‖ := by
    have h1 : 1 ≤ ‖dispFactor t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      exact dispFactor_normSq_ge_one t
    nlinarith [norm_nonneg (dispFactor t)]
  have hnorm_cpow : ‖(dispFactor t) ^ (1 / 2 : ℂ)‖ = ‖dispFactor t‖ ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_of_ne_zero (dispFactor_ne_zero t)]
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [him, hre, mul_zero, Real.exp_zero, div_one]
  rw [norm_inv, hnorm_cpow]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnorm_ge (by norm_num))

/-- Normalized real Gaussian `φ_ℝ(x) = 2^{1/4} e^{-π x²}` on `Fin 1 → ℝ`. -/
def gaussReal (x : Fin 1 → ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π * (x 0) ^ 2)

lemma gaussReal_nonneg (x : Fin 1 → ℝ) : 0 ≤ gaussReal x := by
  unfold gaussReal
  positivity

/-- Complex-valued normalized Gaussian `φ(x) = 2^{1/4} e^{-π x²}` and its free Schrödinger
evolution `stGauss t x = 2^{1/4} (1 + 4π i t)^{-1/2} e^{-π x² / (1 + 4π i t)}`. -/
def gaussFun (x : Fin 1 → ℝ) : ℂ :=
  ((gaussReal x : ℝ) : ℂ)

def stGauss (t : ℝ) (x : Fin 1 → ℝ) : ℂ :=
  (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((dispFactor t) ^ (1 / 2 : ℂ))⁻¹ *
    cexp (-↑π * (↑(x 0)) ^ 2 / dispFactor t)

lemma norm_stGauss (t : ℝ) (x : Fin 1 → ℝ) :
    ‖stGauss t x‖ =
      (2 : ℝ) ^ (1 / 4 : ℝ) * ‖((dispFactor t) ^ (1 / 2 : ℂ))⁻¹‖ *
        Real.exp (-(π / (1 + 16 * π ^ 2 * t ^ 2)) * (x 0) ^ 2) := by
  unfold stGauss
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _), Complex.norm_exp]
  congr 2
  have h : -↑π * (↑(x 0) : ℂ) ^ 2 / dispFactor t =
      ↑(-π * (x 0) ^ 2) * (dispFactor t)⁻¹ := by
    rw [div_eq_mul_inv]
    push_cast
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    inv_dispFactor_re]
  ring

lemma norm_stGauss_le (t : ℝ) (x : Fin 1 → ℝ) :
    ‖stGauss t x‖ ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(π / (1 + 16 * π ^ 2 * t ^ 2)) * (x 0) ^ 2) := by
  rw [norm_stGauss]
  have hc : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have he : 0 ≤ Real.exp (-(π / (1 + 16 * π ^ 2 * t ^ 2)) * (x 0) ^ 2) := (Real.exp_pos _).le
  have h1 : (2 : ℝ) ^ (1 / 4 : ℝ) * ‖((dispFactor t) ^ (1 / 2 : ℂ))⁻¹‖ ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (norm_inv_sqrt_dispFactor_le_one t) hc
  rw [mul_one] at h1
  exact mul_le_mul_of_nonneg_right h1 he

lemma continuous_stGauss_uncurry : Continuous (fun z : ℝ × (Fin 1 → ℝ) => stGauss z.1 z.2) := by
  unfold stGauss
  refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
  · have hcont_z : Continuous (fun z : ℝ × (Fin 1 → ℝ) => dispFactor z.1) := by
      unfold dispFactor
      fun_prop
    have hcpow : Continuous (fun z : ℝ × (Fin 1 → ℝ) => (dispFactor z.1) ^ (1 / 2 : ℂ)) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      exact hcont_z.continuousAt.cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [dispFactor_re]; norm_num)))
    refine hcpow.inv₀ fun z => ?_
    intro h0
    rw [Complex.cpow_eq_zero_iff] at h0
    exact dispFactor_ne_zero z.1 h0.1
  · refine Complex.continuous_exp.comp (Continuous.div ?_ ?_ fun z => dispFactor_ne_zero z.1)
    · fun_prop
    · unfold dispFactor
      fun_prop

lemma integral_gaussReal_sq : ∫ x : Fin 1 → ℝ, (gaussReal x) ^ 2 = 1 := by
  have hchg := mp_equivSpatial1.integral_comp equivSpatial1.measurableEmbedding
    (fun r : ℝ => ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π * r ^ 2)) ^ 2)
  change (∫ x : Fin 1 → ℝ,
    (fun r : ℝ => ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π * r ^ 2)) ^ 2) (equivSpatial1 x)) = 1
  rw [hchg]
  have hsimp : (fun r : ℝ => ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-π * r ^ 2)) ^ 2) =
      fun r : ℝ => (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(2 * π) * r ^ 2) := by
    ext r
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), sq, ← Real.exp_add]
    congr 1
    · norm_num
    · congr 1
      ring
  rw [hsimp, integral_const_mul, integral_gaussian (2 * π),
    show π / (2 * π) = (2 : ℝ)⁻¹ by field_simp [Real.pi_ne_zero],
    Real.sqrt_eq_rpow, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
    mul_inv_cancel₀ (by positivity)]

lemma continuous_stGauss (t : ℝ) : Continuous (stGauss t) := by
  unfold stGauss
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact (by fun_prop : Continuous fun x : Fin 1 → ℝ => -↑π * (↑(x 0) : ℂ) ^ 2).div_const _

lemma integrable_stGauss (t : ℝ) : Integrable (stGauss t) volume := by
  let c : ℝ := π / (1 + 16 * π ^ 2 * t ^ 2)
  have hc : 0 < c := by positivity
  have hdom : Integrable
      ((fun r : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * r ^ 2)) ∘ equivSpatial1) volume :=
    (mp_equivSpatial1.integrable_comp_emb equivSpatial1.measurableEmbedding).mpr
      ((integrable_exp_neg_mul_sq hc).const_mul ((2 : ℝ) ^ (1 / 4 : ℝ)))
  refine Integrable.mono' hdom (continuous_stGauss t).aestronglyMeasurable ?_
  exact ae_of_all volume fun x => norm_stGauss_le t x

lemma memLp_stGauss (t : ℝ) : MemLp (stGauss t) 2 volume := by
  let c : ℝ := π / (1 + 16 * π ^ 2 * t ^ 2)
  have hc : 0 < c := by positivity
  have h2c : 0 < 2 * c := mul_pos two_pos hc
  have hdom1 : MemLp (fun r : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * r ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    refine ((integrable_exp_neg_mul_sq h2c).const_mul (((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2)).congr ?_
    refine ae_of_all volume fun r => ?_
    change ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * Real.exp (-(2 * c) * r ^ 2) =
      ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * r ^ 2)) ^ 2
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hdom : MemLp
      ((fun r : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-c * r ^ 2)) ∘ equivSpatial1) 2 volume :=
    hdom1.comp_measurePreserving mp_equivSpatial1
  refine MemLp.mono' hdom (continuous_stGauss t).aestronglyMeasurable ?_
  exact ae_of_all volume fun x => norm_stGauss_le t x

/-- Exact spatial Fourier integral of the dispersed Schrödinger Gaussian `stGauss t`. -/
lemma fourier_stGauss (t : ℝ) (ξ : Fin 1 → ℝ) :
    ∫ x : Fin 1 → ℝ, cexp (-2 * ↑π * I * ↑(x 0 * ξ 0)) * stGauss t x =
      cexp (-4 * (↑π) ^ 2 * I * ↑t * ↑((ξ 0) ^ 2)) * gaussFun ξ := by
  have hchg := mp_equivSpatial1.integral_comp equivSpatial1.measurableEmbedding
    (fun r : ℝ =>
      cexp (-2 * ↑π * I * ↑(r * ξ 0)) *
        ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((dispFactor t) ^ (1 / 2 : ℂ))⁻¹ *
          cexp (-↑π * (↑r) ^ 2 / dispFactor t)))
  change (∫ x : Fin 1 → ℝ,
      (fun r : ℝ =>
        cexp (-2 * ↑π * I * ↑(r * ξ 0)) *
          ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((dispFactor t) ^ (1 / 2 : ℂ))⁻¹ *
            cexp (-↑π * (↑r) ^ 2 / dispFactor t))) (equivSpatial1 x)) = _
  rw [hchg]
  set b : ℂ := ↑π * (dispFactor t)⁻¹
  have hb : 0 < b.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos Real.pi_pos (inv_dispFactor_re_pos t)
  have hpull :
      (fun r : ℝ =>
        cexp (-2 * ↑π * I * ↑(r * ξ 0)) *
          ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((dispFactor t) ^ (1 / 2 : ℂ))⁻¹ *
            cexp (-↑π * (↑r) ^ 2 / dispFactor t))) =
      fun r : ℝ =>
        ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * ((dispFactor t) ^ (1 / 2 : ℂ))⁻¹) *
          (cexp (I * (-2 * ↑π * ↑(ξ 0)) * ↑r) * cexp (-b * (↑r) ^ 2)) := by
    ext r
    simp only [b, div_eq_mul_inv]
    push_cast
    ring
  rw [hpull, integral_const_mul, fourierIntegral_gaussian hb (-2 * ↑π * ↑(ξ 0))]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : dispFactor t ≠ 0 := dispFactor_ne_zero t
  have hdiv : (↑π : ℂ) / b = dispFactor t := by
    dsimp [b]
    field_simp [hpi, hz]
  have hcpow_ne : (dispFactor t) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    rw [Complex.cpow_eq_zero_iff] at h0
    exact hz h0.1
  have hexp_arg : -(-2 * (↑π : ℂ) * ↑(ξ 0)) ^ 2 / (4 * b) =
      -4 * (↑π) ^ 2 * I * ↑t * ((ξ 0 ^ 2 : ℝ) : ℂ) + ((-π * (ξ 0) ^ 2 : ℝ) : ℂ) := by
    dsimp [b, dispFactor]
    push_cast
    field_simp [hpi, hz]
    ring
  rw [hdiv, hexp_arg, Complex.exp_add]
  have hg : gaussFun ξ =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp ((-π * (ξ 0) ^ 2 : ℝ) : ℂ) := by
    unfold gaussFun gaussReal
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hg]
  linear_combination
    (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
      (cexp (-4 * ↑π ^ 2 * I * ↑t * ↑(ξ 0 ^ 2)) * cexp ↑(-π * ξ 0 ^ 2)) *
      inv_mul_cancel₀ hcpow_ne

lemma stGauss_zero : stGauss 0 = gaussFun := by
  ext x
  unfold stGauss gaussFun gaussReal dispFactor
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  simp

/-- The normalized Gaussian `φ ∈ SpatialL2 1`. -/
def gaussL2 : SpatialL2 1 :=
  (memLp_stGauss 0).toLp (stGauss 0)

lemma gaussL2_ae : (gaussL2 : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] gaussFun := by
  filter_upwards [(memLp_stGauss 0).coeFn_toLp] with x hx
  exact hx.trans (congr_fun stGauss_zero x)

lemma norm_gaussL2 : ‖gaussL2‖ = 1 := by
  have hsq : ‖gaussL2‖ ^ 2 = 1 := by
    rw [lp_norm_sq_eq_integral]
    have hcongr : ∫ x : Fin 1 → ℝ, ‖gaussL2 x‖ ^ 2 = ∫ x : Fin 1 → ℝ, (gaussReal x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [gaussL2_ae] with x hx
      rw [hx, gaussFun, Complex.norm_real, Real.norm_of_nonneg (gaussReal_nonneg x)]
    rw [hcongr, integral_gaussReal_sq]
  nlinarith [norm_nonneg gaussL2]

lemma spatialFT_gaussL2_ae : (spatialFT gaussL2 : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] gaussFun := by
  have hint : Integrable gaussL2 volume :=
    (integrable_stGauss 0).congr (memLp_stGauss 0).coeFn_toLp.symm
  filter_upwards [isSpatialFourier_spatialFT gaussL2 hint] with ξ hξ
  simp only [Fin.sum_univ_one] at hξ
  rw [hξ]
  have hcongr :
      ∫ x : Fin 1 → ℝ, cexp (-2 * ↑π * I * ↑(x 0 * ξ 0)) * gaussL2 x =
        ∫ x : Fin 1 → ℝ, cexp (-2 * ↑π * I * ↑(x 0 * ξ 0)) * stGauss 0 x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_stGauss 0).coeFn_toLp] with x hx
    exact congr_arg (cexp (-2 * ↑π * I * ↑(x 0 * ξ 0)) * ·) hx
  rw [hcongr, fourier_stGauss 0 ξ]
  simp

/-- The free Schrödinger evolution `S(t) φ` equals `stGauss t` almost everywhere for every `t`. -/
lemma schrodGroup_gaussL2_ae (t : ℝ) :
    (schrodGroup t gaussL2 : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] stGauss t := by
  let g : SpatialL2 1 := (memLp_stGauss t).toLp (stGauss t)
  suffices heq : schrodGroup t gaussL2 = g by
    rw [heq]
    exact (memLp_stGauss t).coeFn_toLp
  apply spatialFT.injective
  refine Lp.ext ?_
  have hg_int : Integrable g volume :=
    (integrable_stGauss t).congr (memLp_stGauss t).coeFn_toLp.symm
  filter_upwards [isSchrodingerPropagator_schrodGroup t gaussL2, spatialFT_gaussL2_ae,
    isSpatialFourier_spatialFT g hg_int] with ξ h1 h2 h3
  simp only [Fin.sum_univ_one] at h1 h3
  rw [h1, h2, h3]
  have hcongr :
      ∫ x : Fin 1 → ℝ, cexp (-2 * ↑π * I * ↑(x 0 * ξ 0)) * g x =
        ∫ x : Fin 1 → ℝ, cexp (-2 * ↑π * I * ↑(x 0 * ξ 0)) * stGauss t x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_stGauss t).coeFn_toLp] with x hx
    rw [hx]
  rw [hcongr, fourier_stGauss t ξ]

/-- Explicit `L¹` integral growth bound `∫ ‖stGauss t x‖ dx ≤ 2^{1/4} (1 + 16π² t²)`. -/
lemma integral_norm_stGauss_le (t : ℝ) :
    ∫ x : Fin 1 → ℝ, ‖stGauss t x‖ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + 16 * π ^ 2 * t ^ 2) := by
  set D : ℝ := 1 + 16 * π ^ 2 * t ^ 2
  have hD_pos : 0 < D := by positivity
  have hD_ge : 1 ≤ D := by
    dsimp [D]
    nlinarith [sq_nonneg (π * t)]
  calc
    ∫ x : Fin 1 → ℝ, ‖stGauss t x‖
        ≤ ∫ x : Fin 1 → ℝ, (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(π / D) * (x 0) ^ 2) := by
      refine integral_mono (integrable_stGauss t).norm ?_ (norm_stGauss_le t)
      have h1 : Integrable (fun r : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(π / D) * r ^ 2))
          volume := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
      exact (mp_equivSpatial1.integrable_comp_emb equivSpatial1.measurableEmbedding).mpr h1
    _ = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt D := by
      have hchg := mp_equivSpatial1.integral_comp equivSpatial1.measurableEmbedding
        (fun r : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(π / D) * r ^ 2))
      change (∫ x : Fin 1 → ℝ,
        (fun r : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(π / D) * r ^ 2))
          (equivSpatial1 x)) = _
      rw [hchg, integral_const_mul, integral_gaussian (π / D)]
      congr 2
      field_simp [Real.pi_ne_zero, hD_pos.ne']
    _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * D := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD_pos.le
      have h1 : 1 ≤ Real.sqrt D := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hD_ge
      nlinarith [Real.sqrt_nonneg D]

lemma integral_norm_stGauss_sq (t : ℝ) : ∫ x : Fin 1 → ℝ, ‖stGauss t x‖ ^ 2 = 1 := by
  have hcongr : ∫ x : Fin 1 → ℝ, ‖stGauss t x‖ ^ 2 =
      ∫ x : Fin 1 → ℝ, ‖(schrodGroup t gaussL2) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [schrodGroup_gaussL2_ae t] with x hx
    rw [hx]
  rw [hcongr, ← lp_norm_sq_eq_integral, norm_schrodGroup, norm_gaussL2, one_pow]

/-- Exact time-modulation Fourier integral
`∫ t, (i 1_{[0, 1)}(t) - i 1_{[-1, 0)}(t)) e^{-2π i σ t} dt = (1 - cos(2π σ)) / (π σ)`. -/
def timeMod (t : ℝ) : ℂ :=
  (Ico (0 : ℝ) 1).indicator (fun _ => I) t + (Ico (-1 : ℝ) 0).indicator (fun _ => -I) t

lemma integral_timeMod_exp (σ : ℝ) :
    ∫ t : ℝ, cexp (-2 * ↑π * I * ↑σ * ↑t) * timeMod t =
      (((1 - Real.cos (2 * π * σ)) / (π * σ) : ℝ) : ℂ) := by
  by_cases hσ : σ = 0
  · subst hσ
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, div_zero]
    unfold timeMod
    have hi1 : Integrable ((Ico (0 : ℝ) 1).indicator (fun _ : ℝ => I)) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
    have hi2 : Integrable ((Ico (-1 : ℝ) 0).indicator (fun _ : ℝ => -I)) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
    rw [integral_add hi1 hi2, integral_indicator measurableSet_Ico,
      integral_indicator measurableSet_Ico, setIntegral_const, setIntegral_const]
    simp
  · set ω : ℂ := -2 * ↑π * I * ↑σ
    have hω : ω ≠ 0 := by
      dsimp [ω]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hσ)
    have hftc : ∀ a b : ℝ, a ≤ b →
        ∫ t in Ico a b, cexp (ω * ↑t) = (cexp (ω * ↑b) - cexp (ω * ↑a)) / ω := by
      intro a b hab
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have hderiv : ∀ t ∈ uIcc a b,
          HasDerivAt (fun r : ℝ => cexp (ω * ↑r) / ω) (cexp (ω * ↑t)) t := by
        intro t _
        have h1 : HasDerivAt (fun r : ℝ => ω * (r : ℂ)) ω t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ω
        have h2 : HasDerivAt (fun r : ℝ => cexp (ω * ↑r) / ω) (cexp (ω * ↑t) * ω / ω) t :=
          (h1.cexp).div_const ω
        simpa [mul_div_cancel_right₀ _ hω] using h2
      have hcont : IntervalIntegrable (fun t : ℝ => cexp (ω * ↑t)) volume a b :=
        (by fun_prop : Continuous fun t : ℝ => cexp (ω * ↑t)).intervalIntegrable a b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont, div_sub_div_same]
    have hf1 :
        (fun t : ℝ => cexp (ω * ↑t) * (Ico (0 : ℝ) 1).indicator (fun _ => I) t) =
          (Ico (0 : ℝ) 1).indicator (fun t => I * cexp (ω * ↑t)) := by
      ext t
      by_cases ht : t ∈ Ico (0 : ℝ) 1 <;> simp [ht, mul_comm]
    have hf2 :
        (fun t : ℝ => cexp (ω * ↑t) * (Ico (-1 : ℝ) 0).indicator (fun _ => -I) t) =
          (Ico (-1 : ℝ) 0).indicator (fun t => (-I) * cexp (ω * ↑t)) := by
      ext t
      by_cases ht : t ∈ Ico (-1 : ℝ) 0 <;> simp [ht, mul_comm]
    have hcont_e : Continuous (fun t : ℝ => cexp (ω * ↑t)) := by fun_prop
    have hi1 : Integrable ((Ico (0 : ℝ) 1).indicator (fun t : ℝ => I * cexp (ω * ↑t))) volume :=
      ((hcont_e.const_mul I).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ico_subset_Icc_self |>.integrable_indicator measurableSet_Ico
    have hi2 : Integrable ((Ico (-1 : ℝ) 0).indicator (fun t : ℝ => (-I) * cexp (ω * ↑t)))
        volume :=
      ((hcont_e.const_mul (-I)).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ico_subset_Icc_self |>.integrable_indicator measurableSet_Ico
    have hsplit :
        (fun t : ℝ => cexp (ω * ↑t) * timeMod t) =
          fun t : ℝ =>
            (Ico (0 : ℝ) 1).indicator (fun r => I * cexp (ω * ↑r)) t +
              (Ico (-1 : ℝ) 0).indicator (fun r => (-I) * cexp (ω * ↑r)) t := by
      ext t
      unfold timeMod
      rw [mul_add, congr_fun hf1 t, congr_fun hf2 t]
    rw [hsplit, integral_add hi1 hi2, integral_indicator measurableSet_Ico,
      integral_indicator measurableSet_Ico, integral_const_mul, integral_const_mul,
      hftc 0 1 (by norm_num), hftc (-1) 0 (by norm_num)]
    have hcos : cexp (ω * (1 : ℝ)) + cexp (ω * ((-1 : ℝ) : ℂ)) =
        2 * ↑(Real.cos (2 * π * σ)) := by
      have hp : ω * ((-1 : ℝ) : ℂ) = ↑(2 * π * σ) * I := by
        dsimp [ω]
        push_cast
        ring
      have hm : ω * (1 : ℝ) = -(↑(2 * π * σ) * I) := by
        dsimp [ω]
        push_cast
        ring
      rw [hm, hp, Complex.ofReal_cos, Complex.cos]
      ring
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    have halg :
        I * ((cexp (ω * ↑(1 : ℝ)) - cexp (ω * ↑(0 : ℝ))) / ω) +
          -I * ((cexp (ω * ↑(0 : ℝ)) - cexp (ω * ↑(-1 : ℝ))) / ω) =
          (2 - (cexp (ω * (1 : ℝ)) + cexp (ω * ((-1 : ℝ) : ℂ)))) / (2 * ↑π * ↑σ) := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one,
        Complex.ofReal_neg]
      dsimp [ω]
      field_simp [hpi, hσc, Complex.I_ne_zero]
      ring
    rw [halg, hcos]
    push_cast
    field_simp [hpi, hσc]

/-- Positive-frequency half-kernel `K⁺(σ) = 1_{(0, ∞)}(σ) (1 - cos(2π σ)) / (π σ)`. -/
def kPos (σ : ℝ) : ℝ :=
  if 0 < σ then (1 - Real.cos (2 * π * σ)) / (π * σ) else 0

lemma max_kernel_eq_kPos (σ : ℝ) :
    max ((1 - Real.cos (2 * π * σ)) / (π * σ)) 0 = kPos σ := by
  unfold kPos
  have hnum : 0 ≤ 1 - Real.cos (2 * π * σ) := sub_nonneg.mpr (Real.cos_le_one _)
  by_cases hσ : 0 < σ
  · rw [if_pos hσ]
    exact max_eq_left (div_nonneg hnum (mul_pos Real.pi_pos hσ).le)
  · rw [if_neg hσ]
    have hle : σ ≤ 0 := le_of_not_gt hσ
    exact max_eq_right (div_nonpos_of_nonneg_of_nonpos hnum
      (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hle))

lemma kPos_nonneg (σ : ℝ) : 0 ≤ kPos σ := by
  rw [← max_kernel_eq_kPos]
  exact le_max_right _ _

lemma kPos_le_two (σ : ℝ) : kPos σ ≤ 2 := by
  unfold kPos
  split_ifs with hσ
  · have hpos : 0 < π * σ := mul_pos Real.pi_pos hσ
    have hid : 1 - Real.cos (2 * π * σ) = 2 * Real.sin (π * σ) ^ 2 := by
      have h2 : 2 * π * σ = 2 * (π * σ) := by ring
      rw [h2, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (π * σ)
      linarith
    have hs1 : |Real.sin (π * σ)| ≤ π * σ := by
      simpa [abs_of_pos hpos] using Real.abs_sin_le_abs (x := π * σ)
    have hs2 : |Real.sin (π * σ)| ≤ 1 := Real.abs_sin_le_one (π * σ)
    have hmul : Real.sin (π * σ) ^ 2 ≤ π * σ := by
      rw [← sq_abs, sq]
      calc
        |Real.sin (π * σ)| * |Real.sin (π * σ)| ≤ (π * σ) * 1 :=
          mul_le_mul hs1 hs2 (abs_nonneg _) hpos.le
        _ = π * σ := mul_one _
    rw [hid, div_le_iff₀ hpos]
    linarith
  · norm_num

lemma measurable_kPos : Measurable kPos :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Space-time representative `uFun(t, x) = timeMod(t) · stGauss(t, x)` of our two-atom curve. -/
def uSpacetimeFun (z : ℝ × (Fin 1 → ℝ)) : ℂ :=
  timeMod z.1 * stGauss z.1 z.2

lemma aestronglyMeasurable_uSpacetimeFun : AEStronglyMeasurable uSpacetimeFun volume := by
  have hm : Measurable timeMod :=
    (measurable_const.indicator measurableSet_Ico).add
      (measurable_const.indicator measurableSet_Ico)
  exact (hm.comp measurable_fst).aestronglyMeasurable.mul
    continuous_stGauss_uncurry.aestronglyMeasurable

lemma norm_uSpacetimeFun_le (z : ℝ × (Fin 1 → ℝ)) :
    ‖uSpacetimeFun z‖ ≤
      (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) z.1 *
        Real.exp (-(π / (1 + 16 * π ^ 2)) * (z.2 0) ^ 2) := by
  unfold uSpacetimeFun timeMod
  by_cases h1 : z.1 ∈ Ico (0 : ℝ) 1
  · have hnot2 : z.1 ∉ Ico (-1 : ℝ) 0 := fun hm => not_lt_of_ge h1.1 hm.2
    have hcc : z.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1], h1.2.le⟩
    rw [indicator_of_mem h1, indicator_of_notMem hnot2, add_zero, norm_mul, Complex.norm_I,
      one_mul, indicator_of_mem hcc]
    refine (norm_stGauss_le z.1 z.2).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have ht2 : z.1 ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
    have hd : 1 + 16 * π ^ 2 * z.1 ^ 2 ≤ 1 + 16 * π ^ 2 := by nlinarith [sq_nonneg π]
    have hdiv : π / (1 + 16 * π ^ 2) ≤ π / (1 + 16 * π ^ 2 * z.1 ^ 2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hd
    nlinarith [sq_nonneg (z.2 0)]
  · by_cases h2 : z.1 ∈ Ico (-1 : ℝ) 0
    · have hcc : z.1 ∈ Icc (-1 : ℝ) 1 := ⟨h2.1, by linarith [h2.2]⟩
      rw [indicator_of_notMem h1, indicator_of_mem h2, zero_add, norm_mul, norm_neg,
        Complex.norm_I, one_mul, indicator_of_mem hcc]
      refine (norm_stGauss_le z.1 z.2).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have ht2 : z.1 ^ 2 ≤ 1 := by nlinarith [h2.1, h2.2]
      have hd : 1 + 16 * π ^ 2 * z.1 ^ 2 ≤ 1 + 16 * π ^ 2 := by nlinarith [sq_nonneg π]
      have hdiv : π / (1 + 16 * π ^ 2) ≤ π / (1 + 16 * π ^ 2 * z.1 ^ 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hd
      nlinarith [sq_nonneg (z.2 0)]
    · simp [indicator_of_notMem h1, indicator_of_notMem h2]
      exact mul_nonneg
        (indicator_nonneg (fun _ _ => by positivity) z.1) (Real.exp_pos _).le

lemma integrable_uSpacetimeFun : Integrable uSpacetimeFun volume := by
  have hi1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)))
      volume := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hi2 : Integrable
      ((fun r : ℝ => Real.exp (-(π / (1 + 16 * π ^ 2)) * r ^ 2)) ∘ equivSpatial1) volume :=
    (mp_equivSpatial1.integrable_comp_emb equivSpatial1.measurableEmbedding).mpr
      (integrable_exp_neg_mul_sq (by positivity))
  exact (hi1.mul_prod hi2).mono' aestronglyMeasurable_uSpacetimeFun
    (ae_of_all _ norm_uSpacetimeFun_le)

lemma memLp_uSpacetimeFun : MemLp uSpacetimeFun 2 volume := by
  let c : ℝ := π / (1 + 16 * π ^ 2)
  have hc : 0 < c := by positivity
  have hsq1 : Integrable (fun t : ℝ =>
      ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) t) ^ 2) volume := by
    have heq : (fun t : ℝ =>
        ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) t) ^ 2) =
        (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2) := by
      ext t
      by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
    rw [heq]
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hsq2 : Integrable
      ((fun r : ℝ => (Real.exp (-c * r ^ 2)) ^ 2) ∘ equivSpatial1) volume := by
    have h1 : Integrable (fun r : ℝ => Real.exp (-(2 * c) * r ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    have h1' : Integrable (fun r : ℝ => (Real.exp (-c * r ^ 2)) ^ 2) volume := by
      refine h1.congr (ae_of_all volume fun r => ?_)
      change Real.exp (-(2 * c) * r ^ 2) = (Real.exp (-c * r ^ 2)) ^ 2
      rw [sq (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    exact (mp_equivSpatial1.integrable_comp_emb equivSpatial1.measurableEmbedding).mpr h1'
  have hdom_asm : AEStronglyMeasurable
      (fun z : ℝ × (Fin 1 → ℝ) =>
        (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) z.1 *
          Real.exp (-c * (z.2 0) ^ 2)) volume :=
    ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).aestronglyMeasurable.mul
      (by fun_prop)
  have hdom : MemLp
      (fun z : ℝ × (Fin 1 → ℝ) =>
        (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) z.1 *
          Real.exp (-c * (z.2 0) ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq hdom_asm).mpr ?_
    have hprod : Integrable (fun z : ℝ × (Fin 1 → ℝ) =>
        ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) z.1) ^ 2 *
          (Real.exp (-c * (z.2 0) ^ 2)) ^ 2) volume := hsq1.mul_prod hsq2
    refine hprod.congr (ae_of_all _ fun z => ?_)
    change ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) z.1) ^ 2 *
        (Real.exp (-c * (z.2 0) ^ 2)) ^ 2 =
      ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (2 : ℝ) ^ (1 / 4 : ℝ)) z.1 *
        Real.exp (-c * (z.2 0) ^ 2)) ^ 2
    rw [mul_pow]
  exact hdom.mono' aestronglyMeasurable_uSpacetimeFun (ae_of_all _ norm_uSpacetimeFun_le)

lemma fourier_uSpacetimeFun (q : ℝ × (Fin 1 → ℝ)) :
    ∫ z : ℝ × (Fin 1 → ℝ),
        cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * uSpacetimeFun z =
      gaussFun q.2 *
        (((1 - Real.cos (2 * π * (q.1 + 2 * π * (q.2 0) ^ 2))) /
          (π * (q.1 + 2 * π * (q.2 0) ^ 2)) : ℝ) : ℂ) := by
  let σ : ℝ := q.1 + 2 * π * (q.2 0) ^ 2
  have hint : Integrable
      (fun z : ℝ × (Fin 1 → ℝ) =>
        cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * uSpacetimeFun z)
      (volume.prod volume) := by
    have hu_prod : Integrable uSpacetimeFun (volume.prod volume) := integrable_uSpacetimeFun
    refine hu_prod.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × (Fin 1 → ℝ) =>
        cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0))).aestronglyMeasurable.mul
        aestronglyMeasurable_uSpacetimeFun
    · have he : -2 * (↑π : ℂ) * I * ↑(z.1 * q.1 + z.2 0 * q.2 0) =
          ((-2 * π * (z.1 * q.1 + z.2 0 * q.2 0) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
  change ∫ z : ℝ × (Fin 1 → ℝ), _ ∂(volume.prod volume) = _
  rw [integral_prod _ hint]
  have hinner : ∀ t : ℝ,
      ∫ x : Fin 1 → ℝ,
          cexp (-2 * ↑π * I * ↑(t * q.1 + x 0 * q.2 0)) * uSpacetimeFun (t, x) =
        gaussFun q.2 * (cexp (-2 * ↑π * I * (σ : ℂ) * ↑t) * timeMod t) := by
    intro t
    have hfac :
        (fun x : Fin 1 → ℝ =>
          cexp (-2 * ↑π * I * ↑(t * q.1 + x 0 * q.2 0)) * uSpacetimeFun (t, x)) =
        fun x : Fin 1 → ℝ =>
          (cexp (-2 * ↑π * I * ↑(t * q.1)) * timeMod t) *
            (cexp (-2 * ↑π * I * ↑(x 0 * q.2 0)) * stGauss t x) := by
      ext x
      unfold uSpacetimeFun
      have hsp : cexp (-2 * ↑π * I * ↑(t * q.1 + x 0 * q.2 0)) =
          cexp (-2 * ↑π * I * ↑(t * q.1)) * cexp (-2 * ↑π * I * ↑(x 0 * q.2 0)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsp]
      ring
    rw [hfac, integral_const_mul, fourier_stGauss t q.2]
    have hcomb : cexp (-2 * ↑π * I * ↑(t * q.1)) *
        cexp (-4 * (↑π : ℂ) ^ 2 * I * ↑t * ((q.2 0 ^ 2 : ℝ) : ℂ)) =
        cexp (-2 * ↑π * I * (σ : ℂ) * ↑t) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [σ]
      push_cast
      ring
    calc
      cexp (-2 * ↑π * I * ↑(t * q.1)) * timeMod t *
          (cexp (-4 * (↑π : ℂ) ^ 2 * I * ↑t * ((q.2 0 ^ 2 : ℝ) : ℂ)) * gaussFun q.2)
          = gaussFun q.2 * ((cexp (-2 * ↑π * I * ↑(t * q.1)) *
              cexp (-4 * (↑π : ℂ) ^ 2 * I * ↑t * ((q.2 0 ^ 2 : ℝ) : ℂ))) * timeMod t) := by ring
      _ = gaussFun q.2 * (cexp (-2 * ↑π * I * (σ : ℂ) * ↑t) * timeMod t) := by rw [hcomb]
  simp_rw [hinner, integral_const_mul, integral_timeMod_exp]
  rfl

/-- Gaussian time-mollifier `k_ε(t) = ε⁻¹ e^{-π t² / ε²}` and space-time test wavepacket
`Ψ_ε(t, x) = k_ε(t) stGauss(t, x)`. -/
def timeGauss (ε t : ℝ) : ℝ :=
  ε⁻¹ * Real.exp (-(π / ε ^ 2) * t ^ 2)

lemma timeGauss_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ timeGauss ε t := by
  unfold timeGauss
  positivity

lemma integrable_timeGauss {ε : ℝ} (hε : 0 < ε) : Integrable (timeGauss ε) volume :=
  (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma integral_timeGauss {ε : ℝ} (hε : 0 < ε) : ∫ t : ℝ, timeGauss ε t = 1 := by
  unfold timeGauss
  rw [integral_const_mul, integral_gaussian (π / ε ^ 2),
    show π / (π / ε ^ 2) = ε ^ 2 by field_simp [Real.pi_ne_zero, hε.ne'],
    Real.sqrt_sq hε.le, inv_mul_cancel₀ hε.ne']

lemma fourier_timeGauss {ε : ℝ} (hε : 0 < ε) (σ : ℝ) :
    ∫ t : ℝ, cexp (-2 * ↑π * I * ↑σ * ↑t) * ((timeGauss ε t : ℝ) : ℂ) =
      ((Real.exp (-π * ε ^ 2 * σ ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < ((↑(π / ε ^ 2) : ℂ)).re := by
    rw [Complex.ofReal_re]
    positivity
  have hpull :
      (fun t : ℝ => cexp (-2 * ↑π * I * ↑σ * ↑t) * ((timeGauss ε t : ℝ) : ℂ)) =
      fun t : ℝ =>
        ((ε⁻¹ : ℝ) : ℂ) *
          (cexp (I * (-2 * ↑π * ↑σ) * ↑t) * cexp (-(↑(π / ε ^ 2) : ℂ) * (↑t) ^ 2)) := by
    ext t
    unfold timeGauss
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring
  rw [hpull, integral_const_mul, fourierIntegral_gaussian hb (-2 * ↑π * ↑σ)]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hdiv : (↑π : ℂ) / (↑(π / ε ^ 2) : ℂ) = ((ε ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp [hpi, hεc]
  have hsqrt : (((ε ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (ε : ℂ) := by
    have h12 : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
    rw [h12, ← Complex.ofReal_cpow (sq_nonneg ε), ← Real.sqrt_eq_rpow, Real.sqrt_sq hε.le]
  have hexp : -(-2 * (↑π : ℂ) * ↑σ) ^ 2 / (4 * (↑(π / ε ^ 2) : ℂ)) =
      ↑(-π * ε ^ 2 * σ ^ 2) := by
    push_cast
    field_simp [hpi, hεc]
    ring
  rw [hdiv, hsqrt, hexp, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne',
    Complex.ofReal_one, one_mul, Complex.ofReal_exp]

def psiWaveFun (ε : ℝ) (z : ℝ × (Fin 1 → ℝ)) : ℂ :=
  ((timeGauss ε z.1 : ℝ) : ℂ) * stGauss z.1 z.2

lemma continuous_psiWaveFun (ε : ℝ) : Continuous (psiWaveFun ε) := by
  refine Continuous.mul ?_ continuous_stGauss_uncurry
  unfold timeGauss
  fun_prop

lemma integrable_psiWaveFun {ε : ℝ} (hε : 0 < ε) : Integrable (psiWaveFun ε) volume := by
  change Integrable (psiWaveFun ε) (volume.prod volume)
  refine integrable_prod_iff (continuous_psiWaveFun ε).aestronglyMeasurable |>.mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun t => (integrable_stGauss t).const_mul ((timeGauss ε t : ℝ) : ℂ)
  · have hpoly : Integrable
        (fun t : ℝ => timeGauss ε t * ((2 : ℝ) ^ (1 / 4 : ℝ) * (1 + 16 * π ^ 2 * t ^ 2)))
        volume := by
      have ha : 0 < π / ε ^ 2 := by positivity
      have hi0 : Integrable (fun t : ℝ => Real.exp (-(π / ε ^ 2) * t ^ 2)) volume :=
        integrable_exp_neg_mul_sq ha
      have hi2 : Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(π / ε ^ 2) * t ^ 2)) volume := by
        let a : ℝ := π / (2 * ε ^ 2)
        have ha2 : 0 < a := by positivity
        have hdom2 : Integrable (fun t : ℝ => a⁻¹ * Real.exp (-a * t ^ 2)) volume :=
          (integrable_exp_neg_mul_sq ha2).const_mul a⁻¹
        refine hdom2.mono' (by fun_prop) (ae_of_all volume fun t => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
        have hle1 : a * t ^ 2 ≤ Real.exp (a * t ^ 2) :=
          (by linarith : a * t ^ 2 ≤ a * t ^ 2 + 1).trans (Real.add_one_le_exp (a * t ^ 2))
        have hsplit : Real.exp (-(π / ε ^ 2) * t ^ 2) =
            Real.exp (-a * t ^ 2) * Real.exp (-(a * t ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [a]
          ring
        have hprod1 : (a * t ^ 2) * Real.exp (-(a * t ^ 2)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact hle1
        rw [hsplit, show t ^ 2 * (Real.exp (-a * t ^ 2) * Real.exp (-(a * t ^ 2))) =
          a⁻¹ * ((a * t ^ 2) * Real.exp (-(a * t ^ 2))) * Real.exp (-a * t ^ 2) by
            field_simp [ha2.ne']]
        calc
          a⁻¹ * ((a * t ^ 2) * Real.exp (-(a * t ^ 2))) * Real.exp (-a * t ^ 2)
              ≤ (a⁻¹ * 1) * Real.exp (-a * t ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod1 (inv_nonneg.mpr ha2.le)) (Real.exp_pos _).le
          _ = a⁻¹ * Real.exp (-a * t ^ 2) := by rw [mul_one]
      have heq :
          (fun t : ℝ => timeGauss ε t * ((2 : ℝ) ^ (1 / 4 : ℝ) * (1 + 16 * π ^ 2 * t ^ 2))) =
          fun t : ℝ =>
            (ε⁻¹ * (2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (-(π / ε ^ 2) * t ^ 2) +
              (ε⁻¹ * (2 : ℝ) ^ (1 / 4 : ℝ) * (16 * π ^ 2)) *
                (t ^ 2 * Real.exp (-(π / ε ^ 2) * t ^ 2)) := by
        ext t
        unfold timeGauss
        ring
      rw [heq]
      exact (hi0.const_mul _).add (hi2.const_mul _)
    refine hpoly.mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (continuous_psiWaveFun ε).norm.aestronglyMeasurable.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      have hpull :
          ∫ x : Fin 1 → ℝ, ‖psiWaveFun ε (t, x)‖ =
            timeGauss ε t * ∫ x : Fin 1 → ℝ, ‖stGauss t x‖ := by
        have h1 : (fun x : Fin 1 → ℝ => ‖psiWaveFun ε (t, x)‖) =
            fun x : Fin 1 → ℝ => timeGauss ε t * ‖stGauss t x‖ := by
          ext x
          unfold psiWaveFun
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (timeGauss_nonneg hε t)]
        rw [h1, integral_const_mul]
      rw [hpull]
      exact mul_le_mul_of_nonneg_left (integral_norm_stGauss_le t) (timeGauss_nonneg hε t)

lemma memLp_psiWaveFun {ε : ℝ} (hε : 0 < ε) : MemLp (psiWaveFun ε) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_psiWaveFun ε).aestronglyMeasurable).mpr ?_
  change Integrable (fun z : ℝ × (Fin 1 → ℝ) => ‖psiWaveFun ε z‖ ^ 2) (volume.prod volume)
  have hasm : AEStronglyMeasurable (fun z : ℝ × (Fin 1 → ℝ) => ‖psiWaveFun ε z‖ ^ 2)
      (volume.prod volume) := ((continuous_psiWaveFun ε).norm.pow 2).aestronglyMeasurable
  refine (integrable_prod_iff hasm).mpr ⟨?_, ?_⟩
  · refine ae_of_all _ fun t => ?_
    have heq : (fun x : Fin 1 → ℝ => ‖psiWaveFun ε (t, x)‖ ^ 2) =
        fun x : Fin 1 → ℝ => (timeGauss ε t) ^ 2 * ‖stGauss t x‖ ^ 2 := by
      ext x
      unfold psiWaveFun
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (timeGauss_nonneg hε t)]
    rw [heq]
    have hst_sq : Integrable (fun x : Fin 1 → ℝ => ‖stGauss t x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (memLp_stGauss t).1).mp (memLp_stGauss t)
    exact hst_sq.const_mul _
  · have htime_sq : Integrable (fun t : ℝ => (timeGauss ε t) ^ 2) volume := by
      have heq : (fun t : ℝ => (timeGauss ε t) ^ 2) =
          fun t : ℝ => (ε⁻¹) ^ 2 * Real.exp (-(2 * (π / ε ^ 2)) * t ^ 2) := by
        ext t
        unfold timeGauss
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        congr 2
        ring
      rw [heq]
      exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    refine htime_sq.congr (ae_of_all _ fun t => ?_)
    change (timeGauss ε t) ^ 2 = ∫ x : Fin 1 → ℝ, ‖‖psiWaveFun ε (t, x)‖ ^ 2‖
    have heq' : (fun x : Fin 1 → ℝ => ‖‖psiWaveFun ε (t, x)‖ ^ 2‖) =
        fun x : Fin 1 → ℝ => (timeGauss ε t) ^ 2 * ‖stGauss t x‖ ^ 2 := by
      ext x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      unfold psiWaveFun
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (timeGauss_nonneg hε t)]
    rw [heq', integral_const_mul, integral_norm_stGauss_sq, mul_one]

lemma fourier_psiWaveFun {ε : ℝ} (hε : 0 < ε) (q : ℝ × (Fin 1 → ℝ)) :
    ∫ z : ℝ × (Fin 1 → ℝ),
        cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * psiWaveFun ε z =
      gaussFun q.2 *
        ((Real.exp (-π * ε ^ 2 * (q.1 + 2 * π * (q.2 0) ^ 2) ^ 2) : ℝ) : ℂ) := by
  let σ : ℝ := q.1 + 2 * π * (q.2 0) ^ 2
  have hint : Integrable
      (fun z : ℝ × (Fin 1 → ℝ) =>
        cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * psiWaveFun ε z)
      (volume.prod volume) := by
    have hpsi_prod : Integrable (psiWaveFun ε) (volume.prod volume) := integrable_psiWaveFun hε
    refine hpsi_prod.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (by fun_prop : Continuous fun z : ℝ × (Fin 1 → ℝ) =>
        cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0))).aestronglyMeasurable.mul
        (continuous_psiWaveFun ε).aestronglyMeasurable
    · have he : -2 * (↑π : ℂ) * I * ↑(z.1 * q.1 + z.2 0 * q.2 0) =
          ((-2 * π * (z.1 * q.1 + z.2 0 * q.2 0) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
  change ∫ z : ℝ × (Fin 1 → ℝ), _ ∂(volume.prod volume) = _
  rw [integral_prod _ hint]
  have hinner : ∀ t : ℝ,
      ∫ x : Fin 1 → ℝ,
          cexp (-2 * ↑π * I * ↑(t * q.1 + x 0 * q.2 0)) * psiWaveFun ε (t, x) =
        gaussFun q.2 *
          (cexp (-2 * ↑π * I * (σ : ℂ) * ↑t) * ((timeGauss ε t : ℝ) : ℂ)) := by
    intro t
    have hfac :
        (fun x : Fin 1 → ℝ =>
          cexp (-2 * ↑π * I * ↑(t * q.1 + x 0 * q.2 0)) * psiWaveFun ε (t, x)) =
        fun x : Fin 1 → ℝ =>
          (cexp (-2 * ↑π * I * ↑(t * q.1)) * ((timeGauss ε t : ℝ) : ℂ)) *
            (cexp (-2 * ↑π * I * ↑(x 0 * q.2 0)) * stGauss t x) := by
      ext x
      unfold psiWaveFun
      have hsp : cexp (-2 * ↑π * I * ↑(t * q.1 + x 0 * q.2 0)) =
          cexp (-2 * ↑π * I * ↑(t * q.1)) * cexp (-2 * ↑π * I * ↑(x 0 * q.2 0)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsp]
      ring
    rw [hfac, integral_const_mul, fourier_stGauss t q.2]
    have hcomb : cexp (-2 * ↑π * I * ↑(t * q.1)) *
        cexp (-4 * (↑π : ℂ) ^ 2 * I * ↑t * ((q.2 0 ^ 2 : ℝ) : ℂ)) =
        cexp (-2 * ↑π * I * (σ : ℂ) * ↑t) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [σ]
      push_cast
      ring
    calc
      cexp (-2 * ↑π * I * ↑(t * q.1)) * ((timeGauss ε t : ℝ) : ℂ) *
          (cexp (-4 * (↑π : ℂ) ^ 2 * I * ↑t * ((q.2 0 ^ 2 : ℝ) : ℂ)) * gaussFun q.2)
          = gaussFun q.2 * ((cexp (-2 * ↑π * I * ↑(t * q.1)) *
              cexp (-4 * (↑π : ℂ) ^ 2 * I * ↑t * ((q.2 0 ^ 2 : ℝ) : ℂ))) *
              ((timeGauss ε t : ℝ) : ℂ)) := by ring
      _ = gaussFun q.2 *
            (cexp (-2 * ↑π * I * (σ : ℂ) * ↑t) * ((timeGauss ε t : ℝ) : ℂ)) := by rw [hcomb]
  simp_rw [hinner, integral_const_mul, fourier_timeGauss hε]
  rfl

/-- Logarithmic lower bound on the Gaussian-damped positive-frequency integral at
`ε = 1 / (M + 1)`. -/
lemma harmonic_lower_integral_kPos (M : ℕ) :
    (Real.exp (-π) / (2 * π)) * (∑ m ∈ Finset.range M, (1 : ℝ) / ((m : ℝ) + 1)) ≤
      ∫ σ : ℝ, Real.exp (-π * (1 / ((M : ℝ) + 1)) ^ 2 * σ ^ 2) * kPos σ := by
  set ε : ℝ := 1 / ((M : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let f : ℝ → ℝ := fun σ => Real.exp (-π * ε ^ 2 * σ ^ 2) * kPos σ
  have hf_nonneg : ∀ σ : ℝ, 0 ≤ f σ := fun σ =>
    mul_nonneg (Real.exp_pos _).le (kPos_nonneg σ)
  have hf_int : Integrable f volume := by
    have hdom : Integrable (fun σ : ℝ => (2 : ℝ) * Real.exp (-(π * ε ^ 2) * σ ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul 2
    have hmeas : Measurable f := (by fun_prop : Measurable fun σ : ℝ =>
      Real.exp (-π * ε ^ 2 * σ ^ 2)).mul measurable_kPos
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (hf_nonneg σ), show -(π * ε ^ 2) * σ ^ 2 = -π * ε ^ 2 * σ ^ 2 by ring,
      mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (kPos_le_two σ) (Real.exp_pos _).le
  let I_m : ℕ → Set ℝ := fun m => Ioc ((m : ℝ) + 1 / 4) ((m : ℝ) + 3 / 4)
  have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint I_m := by
    intro m₁ _ m₂ _ hne
    refine Set.disjoint_left.mpr fun σ h1 h2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hlt
      linarith [h2.2, h1.1]
  have hsum_int :
      ∑ m ∈ Finset.range M, ∫ σ in I_m m, f σ ≤ ∫ σ : ℝ, f σ := by
    rw [← integral_biUnion_finset (Finset.range M) (fun m _ => measurableSet_Ioc) hdisj
      (fun m _ => hf_int.integrableOn)]
    exact setIntegral_le_integral hf_int (ae_of_all _ hf_nonneg)
  refine le_trans ?_ hsum_int
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm_lt : m < M := Finset.mem_range.mp hm
  have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) + 1 := by
    have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm_lt.le
    linarith
  set c : ℝ := Real.exp (-π) / (π * ((m : ℝ) + 1))
  have hc_val : (Real.exp (-π) / (2 * π)) * ((1 : ℝ) / ((m : ℝ) + 1)) =
      ∫ _σ in I_m m, c := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
    dsimp [c]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hc_val]
  have hfin : volume (I_m m) ≠ ⊤ := by
    dsimp [I_m]
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  refine setIntegral_mono_on (integrableOn_const hfin) hf_int.integrableOn measurableSet_Ioc ?_
  intro σ hσ
  have hσ_pos : 0 < σ := by linarith [Nat.cast_nonneg (α := ℝ) m, hσ.1]
  have hσ_le : σ ≤ (m : ℝ) + 1 := by linarith [hσ.2]
  have heσ : ε * σ ≤ 1 := by
    dsimp [ε]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hexp_lb : Real.exp (-π) ≤ Real.exp (-π * ε ^ 2 * σ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : (ε * σ) ^ 2 ≤ 1 := by nlinarith [mul_pos hε hσ_pos]
    have : -π * ε ^ 2 * σ ^ 2 = -π * (ε * σ) ^ 2 := by ring
    rw [this]
    nlinarith [Real.pi_pos]
  have hcos_le : Real.cos (2 * π * σ) ≤ 0 := by
    set θ : ℝ := 2 * π * (σ - (m : ℝ))
    have hper : Real.cos (2 * π * σ) = Real.cos θ := by
      have heq : 2 * π * σ = θ + ((m : ℤ) : ℝ) * (2 * π) := by
        dsimp [θ]
        push_cast
        ring
      rw [heq]
      exact Real.cos_add_int_mul_two_pi θ (m : ℤ)
    rw [hper]
    have hθ1 : π / 2 ≤ θ := by
      dsimp [θ]
      nlinarith [hσ.1, Real.pi_pos]
    have hθ2 : θ ≤ π + π / 2 := by
      dsimp [θ]
      nlinarith [hσ.2, Real.pi_pos]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 hθ2
  have hk_lb : 1 / (π * ((m : ℝ) + 1)) ≤ kPos σ := by
    unfold kPos
    rw [if_pos hσ_pos]
    calc
      1 / (π * ((m : ℝ) + 1)) ≤ 1 / (π * σ) :=
        one_div_le_one_div_of_le (mul_pos Real.pi_pos hσ_pos)
          (mul_le_mul_of_nonneg_left hσ_le Real.pi_pos.le)
      _ ≤ (1 - Real.cos (2 * π * σ)) / (π * σ) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos Real.pi_pos hσ_pos).le
  dsimp [f, c]
  rw [div_eq_mul_one_div]
  exact mul_le_mul hexp_lb hk_lb (by positivity) (Real.exp_pos _).le

/-- Cauchy condensation divergence of the harmonic finite sums. -/
lemma harmonic_dyadic_lower (K : ℕ) :
    (K : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ K), (1 : ℝ) / ((m : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
    rw [hsplit, Finset.sum_range_add]
    have htail : (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range (2 ^ K), (1 : ℝ) / (((2 ^ K + j : ℕ) : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      calc
        (1 / 2 : ℝ) = ∑ _j ∈ Finset.range (2 ^ K), (1 : ℝ) / (2 * (2 : ℝ) ^ K) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [hpos.ne']
        _ ≤ ∑ j ∈ Finset.range (2 ^ K), (1 : ℝ) / (((2 ^ K + j : ℕ) : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j + 1 ≤ 2 ^ K := Finset.mem_range.mp hj
          have hle : ((2 ^ K + j : ℕ) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ K := by
            have hnat : 2 ^ K + j + 1 ≤ 2 * 2 ^ K := by omega
            have hcast : ((2 ^ K + j + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ K : ℕ) : ℝ) :=
              Nat.cast_le.mpr hnat
            simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcast
          exact one_div_le_one_div_of_le (by positivity) hle
    rw [Nat.cast_succ]
    linarith

/-- The space-time Fourier positive-part operator is NOT bounded on `U_Δ²(ℝ; L²(ℝ; ℂ))`. -/
theorem not_hasSpacetimeFourierPosBound :
    ¬ HasSpacetimeFourierPosBound spacetimeFT schrodGroup 2 := by
  rintro ⟨C, hC, hbound⟩
  let u : ℝ → SpatialL2 1 := fun t =>
    I • (Ico (0 : ℝ) 1).indicator (fun _ => schrodGroup t gaussL2) t +
      (-I) • (Ico (-1 : ℝ) 0).indicator (fun _ => schrodGroup t gaussL2) t
  have hu_pull : (fun t : ℝ => schrodGroup (-t) (u t)) = fun t : ℝ =>
      I • (Ico (0 : ℝ) 1).indicator (fun _ => gaussL2) t +
        (-I) • (Ico (-1 : ℝ) 0).indicator (fun _ => gaussL2) t := by
    funext t
    have h1 : schrodGroup (-t) ((Ico (0 : ℝ) 1).indicator (fun _ => schrodGroup t gaussL2) t) =
        (Ico (0 : ℝ) 1).indicator (fun _ => gaussL2) t := by
      by_cases ht : t ∈ Ico (0 : ℝ) 1 <;> simp [ht, schrodGroup_neg_apply]
    have h2 : schrodGroup (-t) ((Ico (-1 : ℝ) 0).indicator (fun _ => schrodGroup t gaussL2) t) =
        (Ico (-1 : ℝ) 0).indicator (fun _ => gaussL2) t := by
      by_cases ht : t ∈ Ico (-1 : ℝ) 0 <;> simp [ht, schrodGroup_neg_apply]
    simp only [u, map_add, map_smul, h1, h2]
  have ha0 : IsUPAtom 2 (fun s : ℝ => (Ico (0 : ℝ) 1).indicator (fun _ => gaussL2) s) :=
    isUPAtom_indicator_Ico (by norm_num) norm_gaussL2
  have ha1 : IsUPAtom 2 (fun s : ℝ => (Ico (-1 : ℝ) 0).indicator (fun _ => gaussL2) s) :=
    isUPAtom_indicator_Ico (by norm_num) norm_gaussL2
  obtain ⟨hu_mem, hu_norm⟩ : MemUDeltaP schrodGroup 2 u ∧ uDeltaPNorm schrodGroup 2 u ≤ 2 := by
    obtain ⟨hm, hn⟩ := memUP_and_uPNorm_le_of_two_atoms I (-I) ha0 ha1
    refine ⟨by simpa [MemUDeltaP, hu_pull] using hm, ?_⟩
    unfold uDeltaPNorm
    rw [hu_pull]
    have hI2 : ‖(I : ℂ)‖ + ‖(-I : ℂ)‖ = 2 := by
      rw [norm_neg, Complex.norm_I]
      norm_num
    exact hI2 ▸ hn
  let U : SpacetimeL2 1 := memLp_uSpacetimeFun.toLp uSpacetimeFun
  have hU_slices : RepresentsTimeSlices u U := by
    have hae : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Fin 1 → ℝ ∂volume, U (t, x) = uSpacetimeFun (t, x) :=
      Measure.ae_ae_of_ae_prod memLp_uSpacetimeFun.coeFn_toLp
    filter_upwards [hae] with t ht
    have hu_t : (u t : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun x => uSpacetimeFun (t, x) := by
      by_cases h1 : t ∈ Ico (0 : ℝ) 1
      · have hnot2 : t ∉ Ico (-1 : ℝ) 0 := fun hm => not_lt_of_ge h1.1 hm.2
        have heq : u t = I • schrodGroup t gaussL2 := by
          simp [u, indicator_of_mem h1, indicator_of_notMem hnot2]
        rw [heq]
        filter_upwards [Lp.coeFn_smul I (schrodGroup t gaussL2),
          schrodGroup_gaussL2_ae t] with x hx1 hx2
        simp only [Pi.smul_apply, smul_eq_mul] at hx1
        rw [hx1, hx2]
        simp [uSpacetimeFun, timeMod, indicator_of_mem h1, indicator_of_notMem hnot2]
      · by_cases h2 : t ∈ Ico (-1 : ℝ) 0
        · have heq : u t = (-I) • schrodGroup t gaussL2 := by
            simp [u, indicator_of_notMem h1, indicator_of_mem h2]
          rw [heq]
          filter_upwards [Lp.coeFn_smul (-I) (schrodGroup t gaussL2),
            schrodGroup_gaussL2_ae t] with x hx1 hx2
          simp only [Pi.smul_apply, smul_eq_mul] at hx1
          rw [hx1, hx2]
          simp [uSpacetimeFun, timeMod, indicator_of_notMem h1, indicator_of_mem h2]
        · have heq : u t = 0 := by
            simp [u, indicator_of_notMem h1, indicator_of_notMem h2]
          rw [heq]
          filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Fin 1 → ℝ))] with x hx
          simp only [Pi.zero_apply] at hx
          rw [hx]
          simp [uSpacetimeFun, timeMod, indicator_of_notMem h1, indicator_of_notMem h2]
    filter_upwards [ht, hu_t] with x hx1 hx2
    exact hx1.trans hx2.symm
  let W : SpacetimeL2 1 := posRealPartL2 (spacetimeFT U)
  have hW_pos : IsPosRealPartL2 (spacetimeFT U) W := isPosRealPartL2_posRealPartL2 _
  have hW_ae : ∀ᵐ q : ℝ × (Fin 1 → ℝ) ∂volume,
      W q = ((gaussReal q.2 * kPos (q.1 + 2 * π * (q.2 0) ^ 2) : ℝ) : ℂ) := by
    have hU_int : Integrable U volume :=
      integrable_uSpacetimeFun.congr memLp_uSpacetimeFun.coeFn_toLp.symm
    filter_upwards [hW_pos, isSpacetimeFourier_spacetimeFT U hU_int] with q hq1 hq2
    simp only [Fin.sum_univ_one] at hq2
    have hcongr :
        ∫ z : ℝ × (Fin 1 → ℝ),
            cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * U z =
          ∫ z : ℝ × (Fin 1 → ℝ),
            cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * uSpacetimeFun z := by
      refine integral_congr_ae ?_
      filter_upwards [memLp_uSpacetimeFun.coeFn_toLp] with z hz
      rw [hz]
    rw [hq1, hq2, hcongr, fourier_uSpacetimeFun q]
    unfold gaussFun
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    set κ : ℝ := (1 - Real.cos (2 * π * (q.1 + 2 * π * (q.2 0) ^ 2))) /
      (π * (q.1 + 2 * π * (q.2 0) ^ 2))
    have hmx : max (gaussReal q.2 * κ) 0 = gaussReal q.2 * max κ 0 := by
      simpa using (mul_max_of_nonneg κ 0 (gaussReal_nonneg q.2)).symm
    rw [hmx, max_kernel_eq_kPos]
  obtain ⟨v, hv_slices, hv_mem, hv_norm⟩ := hbound u U W hu_mem hU_slices hW_pos
  have hv_sup : ∀ t : ℝ, ‖v t‖ ≤ 2 * C := by
    intro t
    have h1 : ‖v t‖ = ‖schrodGroup (-t) (v t)‖ := (norm_schrodGroup (-t) (v t)).symm
    rw [h1]
    calc
      ‖schrodGroup (-t) (v t)‖ ≤ uDeltaPNorm schrodGroup 2 v := norm_le_uPNorm hv_mem t
      _ ≤ C * uDeltaPNorm schrodGroup 2 u := hv_norm
      _ ≤ C * 2 := mul_le_mul_of_nonneg_left hu_norm hC
      _ = 2 * C := mul_comm C 2
  have hpair_bound : ∀ M : ℕ,
      (Real.exp (-π) / (2 * π)) * (∑ m ∈ Finset.range M, (1 : ℝ) / ((m : ℝ) + 1)) ≤ 2 * C := by
    intro M
    set ε : ℝ := 1 / ((M : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let Ψ : SpacetimeL2 1 := (memLp_psiWaveFun hε).toLp (psiWaveFun ε)
    have hplanch : inner ℂ (spacetimeFT Ψ) W = inner ℂ Ψ (spacetimeFT.symm W) := by
      simpa using spacetimeFT.inner_map_map Ψ (spacetimeFT.symm W)
    have hub : ‖inner ℂ Ψ (spacetimeFT.symm W)‖ ≤ 2 * C := by
      let V : SpacetimeL2 1 := spacetimeFT.symm W
      rw [L2.inner_def]
      have hnorm_inner : ∀ z : ℝ × (Fin 1 → ℝ),
          ‖inner ℂ (Ψ z) (V z)‖ = ‖Ψ z‖ * ‖V z‖ := fun z => by
        rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
      have hint_prod : Integrable (fun z : ℝ × (Fin 1 → ℝ) => ‖Ψ z‖ * ‖V z‖)
          (volume.prod volume) :=
        (L2.integrable_inner (𝕜 := ℂ) Ψ V).norm.congr (ae_of_all _ hnorm_inner)
      calc
        ‖∫ z : ℝ × (Fin 1 → ℝ), inner ℂ (Ψ z) (V z)‖
            ≤ ∫ z : ℝ × (Fin 1 → ℝ), ‖inner ℂ (Ψ z) (V z)‖ := norm_integral_le_integral_norm _
        _ = ∫ z : ℝ × (Fin 1 → ℝ), ‖Ψ z‖ * ‖V z‖ ∂(volume.prod volume) :=
          integral_congr_ae (ae_of_all _ hnorm_inner)
        _ = ∫ t : ℝ, ∫ x : Fin 1 → ℝ, ‖Ψ (t, x)‖ * ‖V (t, x)‖ :=
          integral_prod _ hint_prod
        _ ≤ ∫ t : ℝ, timeGauss ε t * (2 * C) := by
          refine integral_mono_ae hint_prod.integral_prod_left
            ((integrable_timeGauss hε).mul_const (2 * C)) ?_
          have hΨ_sl : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x : Fin 1 → ℝ ∂volume,
              Ψ (t, x) = psiWaveFun ε (t, x) :=
            Measure.ae_ae_of_ae_prod (memLp_psiWaveFun hε).coeFn_toLp
          filter_upwards [hΨ_sl, hv_slices] with t hΨt hVt
          have hcongr :
              ∫ x : Fin 1 → ℝ, ‖Ψ (t, x)‖ * ‖V (t, x)‖ =
                timeGauss ε t * ∫ x : Fin 1 → ℝ, ‖(schrodGroup t gaussL2) x‖ * ‖v t x‖ := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [hΨt, hVt, schrodGroup_gaussL2_ae t] with x hx1 hx2 hx3
            change ‖Ψ (t, x)‖ * ‖V (t, x)‖ =
              timeGauss ε t * (‖(schrodGroup t gaussL2) x‖ * ‖v t x‖)
            rw [hx1, hx2, hx3]
            unfold psiWaveFun
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (timeGauss_nonneg hε t),
              mul_assoc]
          change (∫ x : Fin 1 → ℝ, ‖Ψ (t, x)‖ * ‖V (t, x)‖) ≤ timeGauss ε t * (2 * C)
          rw [hcongr]
          refine mul_le_mul_of_nonneg_left ?_ (timeGauss_nonneg hε t)
          calc
            ∫ x : Fin 1 → ℝ, ‖(schrodGroup t gaussL2) x‖ * ‖v t x‖
                ≤ ‖schrodGroup t gaussL2‖ * ‖v t‖ :=
              integral_norm_mul_le_lp_norm (schrodGroup t gaussL2) (v t)
            _ = ‖v t‖ := by rw [norm_schrodGroup, norm_gaussL2, one_mul]
            _ ≤ 2 * C := hv_sup t
        _ = 2 * C := by
          rw [integral_mul_const, integral_timeGauss hε, one_mul]
    have hΨ_ft : ∀ᵐ q : ℝ × (Fin 1 → ℝ) ∂volume,
        spacetimeFT Ψ q =
          ((gaussReal q.2 * Real.exp (-π * ε ^ 2 * (q.1 + 2 * π * (q.2 0) ^ 2) ^ 2) : ℝ) : ℂ) := by
      have hΨ_int : Integrable Ψ volume :=
        (integrable_psiWaveFun hε).congr (memLp_psiWaveFun hε).coeFn_toLp.symm
      filter_upwards [isSpacetimeFourier_spacetimeFT Ψ hΨ_int] with q hq
      simp only [Fin.sum_univ_one] at hq
      have hcongr :
          ∫ z : ℝ × (Fin 1 → ℝ),
              cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * Ψ z =
            ∫ z : ℝ × (Fin 1 → ℝ),
              cexp (-2 * ↑π * I * ↑(z.1 * q.1 + z.2 0 * q.2 0)) * psiWaveFun ε z := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_psiWaveFun hε).coeFn_toLp] with z hz
        rw [hz]
      rw [hq, hcongr, fourier_psiWaveFun hε q, gaussFun, Complex.ofReal_mul]
    let Ψhat : SpacetimeL2 1 := spacetimeFT Ψ
    let Hfun : ℝ × (Fin 1 → ℝ) → ℝ := fun q =>
      (gaussReal q.2) ^ 2 *
        (Real.exp (-π * ε ^ 2 * (q.1 + 2 * π * (q.2 0) ^ 2) ^ 2) *
          kPos (q.1 + 2 * π * (q.2 0) ^ 2))
    have hre_ae : (fun q : ℝ × (Fin 1 → ℝ) => RCLike.re (inner ℂ (Ψhat q) (W q)))
        =ᵐ[volume.prod volume] Hfun := by
      filter_upwards [hΨ_ft, hW_ae] with q h1 h2
      change (inner ℂ (Ψhat q) (W q)).re = Hfun q
      rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [Hfun]
      ring
    have hinn_int : Integrable (fun q : ℝ × (Fin 1 → ℝ) => inner ℂ (Ψhat q) (W q))
        (volume.prod volume) := L2.integrable_inner Ψhat W
    have hH_int : Integrable Hfun (volume.prod volume) := hinn_int.re.congr hre_ae
    have hre_eq : RCLike.re (inner ℂ Ψhat W) =
        ∫ σ : ℝ, Real.exp (-π * ε ^ 2 * σ ^ 2) * kPos σ := by
      rw [L2.inner_def,
        show (∫ q : ℝ × (Fin 1 → ℝ), inner ℂ (Ψhat q) (W q)) =
          ∫ q : ℝ × (Fin 1 → ℝ), inner ℂ (Ψhat q) (W q) ∂(volume.prod volume) from rfl,
        ← integral_re hinn_int, integral_congr_ae hre_ae, integral_prod_symm _ hH_int]
      have hslice : ∀ ξ : Fin 1 → ℝ,
          ∫ τ : ℝ, Hfun (τ, ξ) =
            (gaussReal ξ) ^ 2 * ∫ σ : ℝ, Real.exp (-π * ε ^ 2 * σ ^ 2) * kPos σ := by
        intro ξ
        dsimp only [Hfun]
        rw [integral_const_mul,
          integral_add_right_eq_self
            (fun σ : ℝ => Real.exp (-π * ε ^ 2 * σ ^ 2) * kPos σ) (2 * π * (ξ 0) ^ 2)]
      simp_rw [hslice, integral_mul_const, integral_gaussReal_sq, one_mul]
    have hle_norm : RCLike.re (inner ℂ (spacetimeFT Ψ) W) ≤ ‖inner ℂ (spacetimeFT Ψ) W‖ :=
      Complex.re_le_norm _
    rw [hre_eq, hplanch] at hle_norm
    exact (harmonic_lower_integral_kPos M).trans (hle_norm.trans hub)
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * π * Real.exp π * (C + 1))
  have h1 := hpair_bound (2 ^ K)
  have h2 := harmonic_dyadic_lower K
  have hcoeff : 0 < Real.exp (-π) / (2 * π) := by positivity
  have h3 : (Real.exp (-π) / (2 * π)) * ((K : ℝ) / 2) ≤ 2 * C :=
    (mul_le_mul_of_nonneg_left h2 hcoeff.le).trans h1
  have h4 : 2 * (C + 1) < (Real.exp (-π) / (2 * π)) * ((K : ℝ) / 2) := by
    have hmul : (Real.exp (-π) / (2 * π)) * ((8 * π * Real.exp π * (C + 1)) / 2) =
        2 * (C + 1) := by
      have hexp : Real.exp (-π) * Real.exp π = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      calc
        (Real.exp (-π) / (2 * π)) * ((8 * π * Real.exp π * (C + 1)) / 2)
            = (Real.exp (-π) * Real.exp π) * (2 * (C + 1)) * (π / π) := by ring
        _ = 2 * (C + 1) := by rw [hexp, div_self hpi, one_mul, mul_one]
    rw [← hmul]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hK (by norm_num)) hcoeff
  linarith

end Mo255704

/-- Negative answer to MathOverflow 255704 (Question 1): at `d = 1` and `p = 2`, neither the
space-time Fourier positive-part operator nor the spatial Fourier positive-part operator satisfies a
uniform `U_Δ^p` bound. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255704.main) := by
  intro hmain
  have h := hmain 1 (le_refl 1) 2 (by norm_num)
    Mo255704.spatialFT Mo255704.spacetimeFT Mo255704.schrodGroup
    Mo255704.isSpatialFourier_spatialFT
    Mo255704.isSpacetimeFourier_spacetimeFT
    Mo255704.isSchrodingerPropagator_schrodGroup
  exact h.elim Mo255704.not_hasSpacetimeFourierPosBound Mo255704.not_hasSpatialFourierPosBound
