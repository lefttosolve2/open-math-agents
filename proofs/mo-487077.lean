import OMAStatements.S_mo_487077
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

namespace MO487077

open MeasureTheory Filter Topology Metric Set Real FourierTransform SchwartzMap
open scoped BigOperators ENNReal ComplexInnerProductSpace SchwartzMap LineDeriv
open OMA.S_mo_487077

private abbrev ftL2 : L2Space ≃ₗᵢ[ℂ] L2Space := Lp.fourierTransformₗᵢ Space3 ℂ

private lemma ftL2_toLp (φ : 𝓢(Space3, ℂ)) : ftL2 (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume :=
  SchwartzMap.toLp_fourier_eq φ

private def freqCoord (j : Fin 3) (ξ : Space3) : ℝ := 2 * π * ξ j

private def lapSym (ξ : Space3) : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2

private lemma inner_stdBasis (x : Space3) (j : Fin 3) :
    @inner ℝ Space3 _ x (stdBasis j) = x j := by
  simp [stdBasis, PiLp.inner_apply, PiLp.single_apply]

private lemma norm_sq_space3 (x : Space3) : ‖x‖ ^ 2 = ∑ j : Fin 3, x j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp

private lemma lapSym_eq_sum (ξ : Space3) :
    lapSym ξ = ∑ j : Fin 3, freqCoord j ξ ^ 2 := by
  simp only [lapSym, freqCoord, norm_sq_space3, mul_pow, ← Finset.mul_sum]
  ring

private lemma lapSym_nonneg (ξ : Space3) : 0 ≤ lapSym ξ :=
  mul_nonneg (by positivity) (sq_nonneg _)

private lemma freqCoord_sq_le (j : Fin 3) (ξ : Space3) :
    freqCoord j ξ ^ 2 ≤ lapSym ξ := by
  rw [lapSym_eq_sum]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (freqCoord k ξ)) (Finset.mem_univ j)

private lemma l2_inner_eq (f g : L2Space) :
    ⟪f, g⟫ = ∫ x : Space3, starRingEnd ℂ (f x) * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

private lemma eq_of_schwartz_inner_zero {g : L2Space}
    (h : ∀ φ : 𝓢(Space3, ℂ), ⟪φ.toLp 2 volume, g⟫ = 0) : g = 0 := by
  have hd : DenseRange (toLpCLM ℂ (E := Space3) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hcl : ∀ f : L2Space, ⟪f, g⟫ = 0 := fun f => by
    refine DenseRange.induction_on hd f ?_ (fun φ => h φ)
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact inner_self_eq_zero.mp (hcl g)

private lemma schwartz_toLp_ae (φ : 𝓢(Space3, ℂ)) :
    (φ.toLp 2 volume : Space3 → ℂ) =ᵐ[volume] fun x => φ x :=
  φ.coeFn_toLp 2 volume

private lemma inner_toLp_left (φ : 𝓢(Space3, ℂ)) (g : L2Space) :
    ⟪φ.toLp 2 volume, g⟫ = ∫ x : Space3, starRingEnd ℂ (φ x) * g x := by
  rw [l2_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [schwartz_toLp_ae φ] with x hx
  rw [hx]

private lemma integrable_conj_mul (f g : L2Space) :
    Integrable (fun x : Space3 => starRingEnd ℂ ((f : Space3 → ℂ) x) * (g : Space3 → ℂ) x)
      volume := by
  refine ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).mono' ?_
    (Eventually.of_forall fun x => by simp)
  exact (((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable
    (Lp.memLp f).aestronglyMeasurable).mul (Lp.memLp g).aestronglyMeasurable)

private lemma memLp_bdd_mul {f m : Space3 → ℂ} (hf : MemLp f 2 volume)
    (hm : AEStronglyMeasurable m volume) (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ x, ‖m x‖ ≤ C) :
    MemLp (fun x => m x * f x) 2 volume :=
  (hf.norm.const_mul C).mono' (hm.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      simp only [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

private lemma l2_norm_sq_re (f : L2Space) : ‖f‖ ^ 2 = (⟪f, f⟫).re :=
  by
  have h := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)
  have h2 : (((‖f‖ : ℂ) ^ 2)).re = ‖f‖ ^ 2 := by simp [pow_two]
  exact h2.symm.trans h.symm

private lemma l2_inner_re_integral (f g : L2Space) :
    (⟪f, g⟫).re = ∫ x : Space3, (starRingEnd ℂ ((f : Space3 → ℂ) x) * (g : Space3 → ℂ) x).re := by
  rw [l2_inner_eq]
  exact (Complex.reCLM.integral_comp_comm (integrable_conj_mul f g)).symm

private lemma l2_norm_sq_integral (f : L2Space) :
    ‖f‖ ^ 2 = ∫ x : Space3, ‖(f : Space3 → ℂ) x‖ ^ 2 := by
  rw [l2_norm_sq_re, l2_inner_re_integral]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (starRingEnd ℂ ((f : Space3 → ℂ) x) * (f : Space3 → ℂ) x).re = ‖(f : Space3 → ℂ) x‖ ^ 2
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma freqCoord_temperate (j : Fin 3) : (freqCoord j).HasTemperateGrowth := by
  let L : Space3 →L[ℝ] ℝ := (2 * π) • EuclideanSpace.proj j
  have heq : freqCoord j = fun x => L x := by
    ext x; simp [L, freqCoord, EuclideanSpace.proj]
  rw [heq]; exact L.hasTemperateGrowth

private lemma fourier_mom_schwartz (j : Fin 3) (φ : 𝓢(Space3, ℂ)) :
    𝓕 ((-Complex.I) • (∂_{stdBasis j} φ)) =
      smulLeftCLM ℂ (freqCoord j) (𝓕 φ) := by
  have h1 : 𝓕 ((-Complex.I) • (∂_{stdBasis j} φ)) = (-Complex.I) • 𝓕 (∂_{stdBasis j} φ) :=
    (fourierTransformCLM ℂ).map_smul (-Complex.I) (∂_{stdBasis j} φ)
  rw [h1, SchwartzMap.fourier_lineDerivOp_eq]
  ext ξ
  have htg1 : (fun x : Space3 => @inner ℝ Space3 _ x (stdBasis j)).HasTemperateGrowth :=
    ((innerSL ℝ (E := Space3)).flip (stdBasis j)).hasTemperateGrowth
  rw [smul_apply, smul_apply, smulLeftCLM_apply_apply htg1,
    smulLeftCLM_apply_apply (freqCoord_temperate j)]
  simp only [inner_stdBasis, freqCoord, smul_eq_mul, Complex.real_smul]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-2 * (π : ℂ) * (ξ j : ℂ) * 𝓕 φ ξ) * hI

private lemma hasMomentum_iff_fourier (j : Fin 3) (u w : L2Space) :
    HasMomentum j u w ↔
      (ftL2 w : Space3 → ℂ) =ᵐ[volume] fun ξ => (freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ := by
  have hrewrite : ∀ φ : 𝓢(Space3, ℂ),
      (∫ x : Space3, starRingEnd ℂ (φ x) * w x =
        ∫ x : Space3, starRingEnd ℂ (-Complex.I * (∂_{stdBasis j} φ) x) * u x) ↔
      (∫ ξ : Space3, starRingEnd ℂ ((𝓕 φ) ξ) * (ftL2 w : Space3 → ℂ) ξ =
        ∫ ξ : Space3, starRingEnd ℂ ((𝓕 φ) ξ) *
          ((freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ)) := by
    intro φ
    let ψ : 𝓢(Space3, ℂ) := (-Complex.I) • (∂_{stdBasis j} φ)
    have hL : ∫ x : Space3, starRingEnd ℂ (φ x) * w x =
        ∫ ξ : Space3, starRingEnd ℂ ((𝓕 φ) ξ) * (ftL2 w : Space3 → ℂ) ξ := by
      rw [← inner_toLp_left, ← ftL2.inner_map_map, ftL2_toLp, inner_toLp_left]
    have hR : ∫ x : Space3, starRingEnd ℂ (-Complex.I * (∂_{stdBasis j} φ) x) * u x =
        ∫ ξ : Space3, starRingEnd ℂ ((𝓕 φ) ξ) *
          ((freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ) := by
      have h0 : (∫ x : Space3, starRingEnd ℂ (-Complex.I * (∂_{stdBasis j} φ) x) * u x) =
          ⟪ψ.toLp 2 volume, u⟫ := (inner_toLp_left ψ u).symm
      rw [h0, ← ftL2.inner_map_map, ftL2_toLp]
      have hfψ : 𝓕 ψ = smulLeftCLM ℂ (freqCoord j) (𝓕 φ) := fourier_mom_schwartz j φ
      rw [hfψ, inner_toLp_left]
      have htg : (freqCoord j).HasTemperateGrowth := freqCoord_temperate j
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [smulLeftCLM_apply_apply htg, Complex.real_smul, map_mul, Complex.conj_ofReal]
      ring
    rw [hL, hR]
  constructor
  · intro hm
    have hψ : ∀ η : 𝓢(Space3, ℂ),
        ∫ ξ : Space3, starRingEnd ℂ (η ξ) *
          ((ftL2 w : Space3 → ℂ) ξ - (freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ) = 0 := by
      intro η
      let φ : 𝓢(Space3, ℂ) := (fourierEquiv ℂ 𝓢(Space3, ℂ)).symm η
      have hφη : 𝓕 φ = η := (fourierEquiv ℂ 𝓢(Space3, ℂ)).apply_symm_apply η
      have heq := (hrewrite φ).mp (hm φ)
      rw [hφη] at heq
      have hi1 : Integrable (fun ξ => starRingEnd ℂ (η ξ) * (ftL2 w : Space3 → ℂ) ξ) volume :=
        (integrable_conj_mul (η.toLp 2 volume) (ftL2 w)).congr
          (by filter_upwards [schwartz_toLp_ae η] with ξ hξ; rw [hξ])
      have htg : (freqCoord j).HasTemperateGrowth := freqCoord_temperate j
      let η1 : 𝓢(Space3, ℂ) := smulLeftCLM ℂ (freqCoord j) η
      have hi2 : Integrable (fun ξ => starRingEnd ℂ (η ξ) *
          ((freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ)) volume := by
        have hbase := integrable_conj_mul (η1.toLp 2 volume) (ftL2 u)
        refine hbase.congr ?_
        filter_upwards [schwartz_toLp_ae η1] with ξ hξ
        rw [hξ]; simp only [η1, smulLeftCLM_apply_apply htg, Complex.real_smul, map_mul,
          Complex.conj_ofReal]; ring
      have hsub := integral_sub hi1 hi2
      rw [heq, sub_self] at hsub
      refine Eq.trans ?_ hsub
      exact integral_congr_ae (Eventually.of_forall fun ξ => by ring)
    have hcut : ∀ R : ℝ, 0 < R →
        (fun ξ => (ball (0 : Space3) R).indicator
          (fun x => (ftL2 w : Space3 → ℂ) x - (freqCoord j x : ℂ) * (ftL2 u : Space3 → ℂ) x) ξ)
          =ᵐ[volume] 0 := by
      intro R hR
      let gR : Space3 → ℂ := (ball (0 : Space3) R).indicator
        (fun x => (ftL2 w : Space3 → ℂ) x - (freqCoord j x : ℂ) * (ftL2 u : Space3 → ℂ) x)
      have hfu_mem : MemLp (fun x : Space3 => (ball (0 : Space3) R).indicator
          (fun ξ => (freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ) x) 2 volume := by
        have hind_eq : (fun x : Space3 => (ball (0 : Space3) R).indicator
            (fun ξ => (freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ) x) =
            fun ξ => (ball (0 : Space3) R).indicator (fun y => (freqCoord j y : ℂ)) ξ *
              (ftL2 u : Space3 → ℂ) ξ := by
          ext ξ; by_cases hξ : ξ ∈ ball (0 : Space3) R <;> simp [hξ]
        rw [hind_eq]
        refine memLp_bdd_mul (Lp.memLp (ftL2 u)) ?_ (2 * π * R) (by positivity) fun ξ => ?_
        · exact (Complex.continuous_ofReal.comp
            (continuous_const.mul (PiLp.continuous_apply 2 _ j))).aestronglyMeasurable.indicator
            measurableSet_ball
        · by_cases hξ : ξ ∈ ball (0 : Space3) R
          · simp only [indicator_of_mem hξ, freqCoord, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_of_pos (mul_pos two_pos pi_pos)]
            have hle : |ξ j| ≤ ‖ξ‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
            have hlt : ‖ξ‖ < R := mem_ball_zero_iff.mp hξ
            nlinarith [pi_pos]
          · simp only [indicator_of_notMem hξ, norm_zero]; positivity
      have hgR_mem : MemLp gR 2 volume := by
        have h1 : MemLp ((ball (0 : Space3) R).indicator (ftL2 w : Space3 → ℂ)) 2 volume :=
          (Lp.memLp (ftL2 w)).indicator measurableSet_ball
        refine (h1.sub hfu_mem).ae_eq (Eventually.of_forall fun ξ => ?_)
        by_cases hξ : ξ ∈ ball (0 : Space3) R <;> simp [gR, hξ]
      let gLp : L2Space := hgR_mem.toLp gR
      have hvan : ∀ χ : Space3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          tsupport χ ⊆ ball (0 : Space3) R →
          ∫ ξ : Space3, starRingEnd ℂ (χ ξ) * (gLp : Space3 → ℂ) ξ = 0 := by
        intro χ hχ hcs hsub
        let η : 𝓢(Space3, ℂ) := hcs.toSchwartzMap hχ
        rw [← hψ η]
        refine integral_congr_ae ?_
        filter_upwards [hgR_mem.coeFn_toLp] with ξ hξ
        rw [hξ]
        by_cases hb : ξ ∈ ball (0 : Space3) R
        · simp [gR, hb, η]
        · have hχ0 : χ ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm => hb (hsub hm)
          simp [hχ0, η]
      have hae_ball : ∀ᵐ ξ ∂(volume.restrict (ball (0 : Space3) R)),
          (gLp : Space3 → ℂ) ξ = 0 := by
        have hreal : ∀ (f : Space3 → ℝ), LocallyIntegrableOn f (ball (0 : Space3) R) volume →
            (∀ χ : Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
              tsupport χ ⊆ ball (0 : Space3) R → ∫ ξ, χ ξ * f ξ = 0) →
            ∀ᵐ ξ ∂(volume.restrict (ball (0 : Space3) R)), f ξ = 0 := by
          intro f hfl hzf
          rw [ae_restrict_iff' measurableSet_ball]
          exact isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfl
            fun χ hχ hcs hsub => by simpa [smul_eq_mul] using hzf χ hχ hcs hsub
        have hli : LocallyIntegrableOn (gLp : Space3 → ℂ) (ball (0 : Space3) R) volume :=
          ((Lp.memLp gLp).locallyIntegrable (by norm_num)).locallyIntegrableOn _
        have hre := hreal (fun ξ => ((gLp : Space3 → ℂ) ξ).re)
          (fun x hx => let ⟨t, ht, hti⟩ := hli x hx; ⟨t, ht, Complex.reCLM.integrable_comp hti⟩) fun χ hχ hcs hsub => by
            have hc := hvan (fun ξ => (χ ξ : ℂ)) (Complex.ofRealCLM.contDiff.comp hχ)
              (hcs.comp_left Complex.ofReal_zero)
              ((closure_minimal (fun x hx => subset_tsupport χ (by simpa using hx)) (isClosed_tsupport χ)).trans hsub)
            have := congr_arg (fun z : ℂ => Complex.reCLM z) hc
            rw [← Complex.reCLM.integral_comp_comm] at this
            · simpa [Complex.mul_re] using this
            · let hη : 𝓢(Space3, ℂ) := (hcs.comp_left Complex.ofReal_zero).toSchwartzMap
                (Complex.ofRealCLM.contDiff.comp hχ)
              exact (integrable_conj_mul (hη.toLp 2 volume) gLp).congr
                (by filter_upwards [schwartz_toLp_ae hη] with ξ hξ; rw [hξ]; rfl)
        have him := hreal (fun ξ => ((gLp : Space3 → ℂ) ξ).im)
          (fun x hx => let ⟨t, ht, hti⟩ := hli x hx; ⟨t, ht, Complex.imCLM.integrable_comp hti⟩) fun χ hχ hcs hsub => by
            have hts : tsupport (fun ξ => (χ ξ : ℂ)) ⊆ ball (0 : Space3) R :=
              (closure_minimal (fun x hx => subset_tsupport χ (by simpa using hx)) (isClosed_tsupport χ)).trans hsub
            have hc := hvan (fun ξ => (χ ξ : ℂ)) (Complex.ofRealCLM.contDiff.comp hχ)
              (hcs.comp_left Complex.ofReal_zero) hts
            have := congr_arg (fun z : ℂ => Complex.imCLM z) hc
            rw [← Complex.imCLM.integral_comp_comm] at this
            · simpa [Complex.mul_im] using this
            · let hη : 𝓢(Space3, ℂ) := (hcs.comp_left Complex.ofReal_zero).toSchwartzMap
                (Complex.ofRealCLM.contDiff.comp hχ)
              exact (integrable_conj_mul (hη.toLp 2 volume) gLp).congr
                (by filter_upwards [schwartz_toLp_ae hη] with ξ hξ; rw [hξ]; rfl)
        filter_upwards [hre, him] with ξ hr hi
        exact Complex.ext hr hi
      rw [ae_restrict_iff' measurableSet_ball] at hae_ball
      filter_upwards [hae_ball, hgR_mem.coeFn_toLp] with ξ h1 h2
      by_cases hb : ξ ∈ ball (0 : Space3) R
      · have := h1 hb; rwa [h2] at this
      · simp [hb]
    have hall : ∀ᵐ ξ ∂volume, ∀ n : ℕ,
        (ball (0 : Space3) ((n : ℝ) + 1)).indicator
          (fun x => (ftL2 w : Space3 → ℂ) x - (freqCoord j x : ℂ) * (ftL2 u : Space3 → ℂ) x) ξ = 0 :=
      ae_all_iff.mpr fun n => hcut ((n : ℝ) + 1) (by positivity)
    filter_upwards [hall] with ξ hξ
    obtain ⟨n, hn⟩ := exists_nat_gt ‖ξ‖
    have hb : ξ ∈ ball (0 : Space3) ((n : ℝ) + 1) :=
      mem_ball_zero_iff.mpr (by linarith)
    have := hξ n; simp only [indicator_of_mem hb] at this
    exact sub_eq_zero.mp this
  · intro hae φ
    refine (hrewrite φ).mpr ?_
    exact integral_congr_ae (by filter_upwards [hae] with ξ hξ; rw [hξ])

private lemma hasMomentum_unique {j : Fin 3} {u w₁ w₂ : L2Space}
    (h1 : HasMomentum j u w₁) (h2 : HasMomentum j u w₂) : w₁ = w₂ := by
  apply (ftL2).injective
  apply Lp.ext_iff.mpr
  exact ((hasMomentum_iff_fourier j u w₁).mp h1).trans
    ((hasMomentum_iff_fourier j u w₂).mp h2).symm

private lemma hasMomentum_schwartz (j : Fin 3) (φ : 𝓢(Space3, ℂ)) :
    HasMomentum j (φ.toLp 2 volume) (((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume) := by
  rw [hasMomentum_iff_fourier, ftL2_toLp, ftL2_toLp,
    fourier_mom_schwartz]
  have htg : (freqCoord j).HasTemperateGrowth := freqCoord_temperate j
  filter_upwards [schwartz_toLp_ae (smulLeftCLM ℂ (freqCoord j) (𝓕 φ)),
    schwartz_toLp_ae (𝓕 φ)] with ξ h1 h2
  rw [h1, h2, smulLeftCLM_apply_apply htg, Complex.real_smul]

private lemma hasMomentum_add {j : Fin 3} {u₁ u₂ w₁ w₂ : L2Space}
    (h1 : HasMomentum j u₁ w₁) (h2 : HasMomentum j u₂ w₂) :
    HasMomentum j (u₁ + u₂) (w₁ + w₂) := by
  rw [hasMomentum_iff_fourier] at h1 h2 ⊢
  rw [map_add, map_add]
  filter_upwards [Lp.coeFn_add (ftL2 w₁) (ftL2 w₂), Lp.coeFn_add (ftL2 u₁) (ftL2 u₂), h1, h2]
    with ξ hw hu e1 e2
  simp only [Pi.add_apply] at hw hu; rw [hw, hu, e1, e2]; ring

private lemma hasMomentum_sub {j : Fin 3} {u₁ u₂ w₁ w₂ : L2Space}
    (h1 : HasMomentum j u₁ w₁) (h2 : HasMomentum j u₂ w₂) :
    HasMomentum j (u₁ - u₂) (w₁ - w₂) := by
  rw [hasMomentum_iff_fourier] at h1 h2 ⊢
  have hfw : ftL2 (w₁ - w₂) = ftL2 w₁ - ftL2 w₂ := map_sub (ftL2) w₁ w₂
  have hfu : ftL2 (u₁ - u₂) = ftL2 u₁ - ftL2 u₂ := map_sub (ftL2) u₁ u₂
  rw [hfw, hfu]
  filter_upwards [Lp.coeFn_sub (ftL2 w₁) (ftL2 w₂), Lp.coeFn_sub (ftL2 u₁) (ftL2 u₂), h1, h2]
    with ξ hw hu e1 e2
  simp only [Pi.sub_apply] at hw hu; rw [hw, hu, e1, e2]; ring

private lemma hasMomentum_smul {j : Fin 3} (c : ℂ) {u w : L2Space}
    (h : HasMomentum j u w) : HasMomentum j (c • u) (c • w) := by
  rw [hasMomentum_iff_fourier] at h ⊢
  rw [map_smul, map_smul]
  filter_upwards [Lp.coeFn_smul c (ftL2 w), Lp.coeFn_smul c (ftL2 u), h] with ξ hw hu e
  simp only [Pi.smul_apply, smul_eq_mul] at hw hu; rw [hw, hu, e]; ring

private lemma hasMomentum_closed {j : Fin 3} {un wn : ℕ → L2Space} {u w : L2Space}
    (hm : ∀ n, HasMomentum j (un n) (wn n))
    (hu : Tendsto un atTop (𝓝 u)) (hw : Tendsto wn atTop (𝓝 w)) :
    HasMomentum j u w := fun φ => by
  have hcL : Tendsto (fun n => ⟪φ.toLp 2 volume, wn n⟫) atTop (𝓝 ⟪φ.toLp 2 volume, w⟫) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hw
  let ψ : 𝓢(Space3, ℂ) := (-Complex.I) • (∂_{stdBasis j} φ)
  have hcR : Tendsto (fun n => ⟪ψ.toLp 2 volume, un n⟫) atTop (𝓝 ⟪ψ.toLp 2 volume, u⟫) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hu
  have heq : ∀ n, ⟪φ.toLp 2 volume, wn n⟫ = ⟪ψ.toLp 2 volume, un n⟫ := fun n => by
    rw [inner_toLp_left, inner_toLp_left]; exact hm n φ
  have hψu : ⟪ψ.toLp 2 volume, u⟫ = ∫ x : Space3, starRingEnd ℂ (-Complex.I * (∂_{stdBasis j} φ) x) * (u : Space3 → ℂ) x := inner_toLp_left ψ u
  rw [← inner_toLp_left φ w, ← hψu]
  exact tendsto_nhds_unique hcL (by simpa only [← heq] using hcR)

private lemma hasMomentum_symm {j : Fin 3} {u₁ u₂ w₁ w₂ : L2Space}
    (h1 : HasMomentum j u₁ w₁) (h2 : HasMomentum j u₂ w₂) :
    ⟪w₁, u₂⟫ = ⟪u₁, w₂⟫ := by
  conv_lhs => rw [← ftL2.inner_map_map]
  conv_rhs => rw [← ftL2.inner_map_map]
  rw [l2_inner_eq, l2_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [(hasMomentum_iff_fourier j u₁ w₁).mp h1,
    (hasMomentum_iff_fourier j u₂ w₂).mp h2] with ξ e1 e2
  rw [e1, e2, map_mul, Complex.conj_ofReal]; ring

private lemma inSobolevH2_iff_fourier (u : L2Space) :
    InSobolevH2 u ↔ MemLp (fun ξ : Space3 => (lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ) 2 volume := by
  constructor
  · rintro ⟨w, w2, hw, hw2⟩
    have hsum : (ftL2 (∑ j : Fin 3, w2 j j) : Space3 → ℂ) =ᵐ[volume]
        fun ξ => (lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ := by
      have hfsum : ftL2 (∑ j : Fin 3, w2 j j) = ∑ j : Fin 3, ftL2 (w2 j j) :=
        map_sum (ftL2).toLinearMap _ _
      rw [hfsum]
      have hdiag : ∀ j : Fin 3, (ftL2 (w2 j j) : Space3 → ℂ) =ᵐ[volume]
          fun ξ => (freqCoord j ξ ^ 2 : ℂ) * (ftL2 u : Space3 → ℂ) ξ := fun j => by
        filter_upwards [(hasMomentum_iff_fourier j (w j) (w2 j j)).mp (hw2 j j),
          (hasMomentum_iff_fourier j u (w j)).mp (hw j)] with ξ e2 e1
        rw [e2, e1]; ring
      rw [Fin.sum_univ_three]
      filter_upwards [Lp.coeFn_add (ftL2 (w2 0 0) + ftL2 (w2 1 1)) (ftL2 (w2 2 2)),
        Lp.coeFn_add (ftL2 (w2 0 0)) (ftL2 (w2 1 1)),
        hdiag 0, hdiag 1, hdiag 2] with ξ ha1 ha2 d0 d1 d2
      simp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, d0, d1, d2, lapSym_eq_sum, Fin.sum_univ_three]; push_cast; ring
    exact (Lp.memLp (ftL2 (∑ j : Fin 3, w2 j j))).ae_eq hsum
  · intro hlap
    have hm1 : ∀ j : Fin 3,
        MemLp (fun ξ : Space3 => (freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ) 2 volume := by
      intro j
      have hasm : AEStronglyMeasurable
          (fun ξ : Space3 => (freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ) volume :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ j))).aestronglyMeasurable).mul
          (Lp.memLp (ftL2 u)).aestronglyMeasurable
      refine MemLp.mono' (((Lp.memLp (ftL2 u)).add hlap).norm) hasm (Eventually.of_forall fun ξ => ?_)
      change ‖(freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ‖ ≤
        ‖(ftL2 u : Space3 → ℂ) ξ + (lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsq : |freqCoord j ξ| ≤ 1 + lapSym ξ := by
        have := freqCoord_sq_le j ξ
        nlinarith [sq_nonneg (|freqCoord j ξ| - 1), abs_nonneg (freqCoord j ξ), sq_abs (freqCoord j ξ)]
      have hpos : 0 ≤ lapSym ξ := lapSym_nonneg ξ
      have heq_norm : ‖(ftL2 u : Space3 → ℂ) ξ + (lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ‖ =
          (1 + lapSym ξ) * ‖(ftL2 u : Space3 → ℂ) ξ‖ := by
        have : (ftL2 u : Space3 → ℂ) ξ + (lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ =
            (((1 + lapSym ξ : ℝ) : ℂ)) * (ftL2 u : Space3 → ℂ) ξ := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      rw [heq_norm]
      exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    have hm2 : ∀ j k : Fin 3, MemLp (fun ξ : Space3 =>
        (freqCoord k ξ : ℂ) * ((freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ)) 2 volume := by
      intro j k
      have hasm : AEStronglyMeasurable (fun ξ : Space3 =>
          (freqCoord k ξ : ℂ) * ((freqCoord j ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ)) volume :=
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ k))).aestronglyMeasurable).mul
          (hm1 j).aestronglyMeasurable
      refine MemLp.mono hlap hasm (Eventually.of_forall fun ξ => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [abs_of_nonneg (lapSym_nonneg ξ)]
      have hj := freqCoord_sq_le j ξ
      have hk := freqCoord_sq_le k ξ
      nlinarith [sq_nonneg (|freqCoord k ξ| - |freqCoord j ξ|),
        sq_abs (freqCoord k ξ), sq_abs (freqCoord j ξ)]
    let w : Fin 3 → L2Space := fun j => ftL2.symm ((hm1 j).toLp _)
    let w2 : Fin 3 → Fin 3 → L2Space := fun j k => ftL2.symm ((hm2 j k).toLp _)
    refine ⟨w, w2, fun j => ?_, fun j k => ?_⟩
    · rw [hasMomentum_iff_fourier]; simp only [w, LinearIsometryEquiv.apply_symm_apply]
      exact (hm1 j).coeFn_toLp
    · rw [hasMomentum_iff_fourier]; simp only [w, w2, LinearIsometryEquiv.apply_symm_apply]
      filter_upwards [(hm2 j k).coeFn_toLp, (hm1 j).coeFn_toLp] with ξ h2 h1
      rw [h2, h1]

open Classical in
private def freeLap (u : L2Space) : L2Space :=
  if h : InSobolevH2 u then
    ftL2.symm (((inSobolevH2_iff_fourier u).mp h).toLp
      (fun ξ => (lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ))
  else 0

private lemma fourier_freeLap {u : L2Space} (hu : InSobolevH2 u) :
    (ftL2 (freeLap u) : Space3 → ℂ) =ᵐ[volume]
      fun ξ => (lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ := by
  unfold freeLap; rw [dif_pos hu, LinearIsometryEquiv.apply_symm_apply]
  exact ((inSobolevH2_iff_fourier u).mp hu).coeFn_toLp

private lemma freeLap_eq_sum {u : L2Space} {w : Fin 3 → L2Space} {w2 : Fin 3 → Fin 3 → L2Space}
    (hw : ∀ j, HasMomentum j u (w j)) (hw2 : ∀ j k, HasMomentum k (w j) (w2 j k)) :
    ∑ j : Fin 3, w2 j j = freeLap u := by
  have hu : InSobolevH2 u := ⟨w, w2, hw, hw2⟩
  apply (ftL2).injective
  apply Lp.ext_iff.mpr
  have hfsum : ftL2 (∑ j : Fin 3, w2 j j) = ∑ j : Fin 3, ftL2 (w2 j j) :=
    map_sum (ftL2).toLinearMap _ _
  rw [hfsum]
  have hdiag : ∀ j : Fin 3, (ftL2 (w2 j j) : Space3 → ℂ) =ᵐ[volume]
      fun ξ => (freqCoord j ξ ^ 2 : ℂ) * (ftL2 u : Space3 → ℂ) ξ := fun j => by
    filter_upwards [(hasMomentum_iff_fourier j (w j) (w2 j j)).mp (hw2 j j),
      (hasMomentum_iff_fourier j u (w j)).mp (hw j)] with ξ e2 e1
    rw [e2, e1]; ring
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (ftL2 (w2 0 0) + ftL2 (w2 1 1)) (ftL2 (w2 2 2)),
    Lp.coeFn_add (ftL2 (w2 0 0)) (ftL2 (w2 1 1)),
    hdiag 0, hdiag 1, hdiag 2, fourier_freeLap hu] with ξ ha1 ha2 d0 d1 d2 hfl
  simp only [Pi.add_apply] at ha1 ha2
  rw [ha1, ha2, d0, d1, d2, hfl, lapSym_eq_sum, Fin.sum_univ_three]; push_cast; ring

private lemma inner_freeLap_symm {u v : L2Space} (hu : InSobolevH2 u) (hv : InSobolevH2 v) :
    ⟪freeLap u, v⟫ = ⟪u, freeLap v⟫ := by
  conv_lhs => rw [← ftL2.inner_map_map]
  conv_rhs => rw [← ftL2.inner_map_map]
  rw [l2_inner_eq, l2_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_freeLap hu, fourier_freeLap hv] with ξ eu ev
  rw [eu, ev, map_mul, Complex.conj_ofReal]; ring

private lemma inner_freeLap_eq_mom_sq {u : L2Space} {w : Fin 3 → L2Space}
    (hu : InSobolevH2 u) (hw : ∀ j, HasMomentum j u (w j)) :
    ⟪u, freeLap u⟫ = ((∑ j : Fin 3, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨w', w2, hw', hw2⟩ := hu
  have hweq : ∀ j, w' j = w j := fun j => hasMomentum_unique (hw' j) (hw j)
  rw [← freeLap_eq_sum hw' hw2, inner_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hasMomentum_symm (hw' j) (hw2 j j), hweq j, inner_self_eq_norm_sq_to_K]
  rfl

private lemma inner_freeLap_mom_comm {j : Fin 3} {u₁ u₂ w₁ w₂ : L2Space}
    (hu₁ : InSobolevH2 u₁) (hu₂ : InSobolevH2 u₂)
    (hw₁ : HasMomentum j u₁ w₁) (hw₂ : HasMomentum j u₂ w₂) :
    ⟪freeLap u₁, w₂⟫ = ⟪w₁, freeLap u₂⟫ := by
  conv_lhs => rw [← ftL2.inner_map_map]
  conv_rhs => rw [← ftL2.inner_map_map]
  rw [l2_inner_eq, l2_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_freeLap hu₁, fourier_freeLap hu₂,
    (hasMomentum_iff_fourier j u₁ w₁).mp hw₁,
    (hasMomentum_iff_fourier j u₂ w₂).mp hw₂] with ξ fl1 fl2 m1 m2
  rw [fl1, fl2, m1, m2, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]; ring

private def boundedMultCLM (m : Space3 → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ξ, ‖m ξ‖ ≤ C) : L2Space →L[ℂ] L2Space :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_bdd_mul (Lp.memLp f) hm C hC hb).toLp
        (fun ξ => m ξ * (f : Space3 → ℂ) ξ)
      map_add' := fun f g => by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_bdd_mul (Lp.memLp (f + g)) hm C hC hb).coeFn_toLp,
          Lp.coeFn_add ((memLp_bdd_mul (Lp.memLp f) hm C hC hb).toLp _)
            ((memLp_bdd_mul (Lp.memLp g) hm C hC hb).toLp _),
          (memLp_bdd_mul (Lp.memLp f) hm C hC hb).coeFn_toLp,
          (memLp_bdd_mul (Lp.memLp g) hm C hC hb).coeFn_toLp,
          Lp.coeFn_add f g] with ξ hfg hs hf hg ha
        simp only [Pi.add_apply] at hs ha; rw [hfg, hs, hf, hg, ha, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_bdd_mul (Lp.memLp (c • f)) hm C hC hb).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bdd_mul (Lp.memLp f) hm C hC hb).toLp _),
          (memLp_bdd_mul (Lp.memLp f) hm C hC hb).coeFn_toLp,
          Lp.coeFn_smul c f] with ξ hcf hs hf ha
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hs ha ⊢
        rw [hcf, hs, hf, ha]; ring }
    C
    (fun f => by
      change ‖(memLp_bdd_mul (Lp.memLp f) hm C hC hb).toLp (fun ξ => m ξ * (f : Space3 → ℂ) ξ)‖ ≤ C * ‖f‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_bdd_mul (Lp.memLp f) hm C hC hb).coeFn_toLp]
      have h3 : eLpNorm (fun x => m x * (f : Space3 → ℂ) x) 2 volume ≤
          eLpNorm (fun x => (C : ℂ) * (f : Space3 → ℂ) x) 2 volume :=
        eLpNorm_mono_ae (Eventually.of_forall fun ξ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))
      have h4 : eLpNorm (fun x => (C : ℂ) * (f : Space3 → ℂ) x) 2 volume =
          ENNReal.ofReal C * eLpNorm (f : Space3 → ℂ) 2 volume := by
        change eLpNorm ((C : ℂ) • (f : Space3 → ℂ)) 2 volume = ENNReal.ofReal C * eLpNorm (f : Space3 → ℂ) 2 volume
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hC]
      rw [h4] at h3
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h3).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]))

private lemma boundedMultCLM_ae (m : Space3 → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ξ, ‖m ξ‖ ≤ C) (f : L2Space) :
    (boundedMultCLM m hm C hC hb f : Space3 → ℂ) =ᵐ[volume] fun ξ => m ξ * (f : Space3 → ℂ) ξ :=
  (memLp_bdd_mul (Lp.memLp f) hm C hC hb).coeFn_toLp

private def freeRes (μ : ℝ) (hμ : 0 < μ) : L2Space →L[ℂ] L2Space :=
  (ftL2).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedMultCLM (fun ξ => (((lapSym ξ + μ)⁻¹ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        ((Continuous.inv₀ ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
          fun ξ => ne_of_gt (add_pos_of_nonneg_of_pos (lapSym_nonneg ξ) hμ)))).aestronglyMeasurable
      μ⁻¹ (inv_nonneg.mpr hμ.le)
      (fun ξ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [lapSym_nonneg ξ]))]
        exact inv_anti₀ hμ (by linarith [lapSym_nonneg ξ]))).comp
      (ftL2).toContinuousLinearEquiv.toContinuousLinearMap)

private lemma fourier_freeRes (μ : ℝ) (hμ : 0 < μ) (g : L2Space) :
    (ftL2 (freeRes μ hμ g) : Space3 → ℂ) =ᵐ[volume]
      fun ξ => (((lapSym ξ + μ)⁻¹ : ℝ) : ℂ) * (ftL2 g : Space3 → ℂ) ξ := by
  unfold freeRes
  simp only [ContinuousLinearMap.comp_apply]
  change (ftL2 (ftL2.symm _) : Space3 → ℂ) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact boundedMultCLM_ae _ _ _ _ _ (ftL2 g)

private lemma freeRes_inH2 (μ : ℝ) (hμ : 0 < μ) (g : L2Space) :
    InSobolevH2 (freeRes μ hμ g) := by
  rw [inSobolevH2_iff_fourier]
  have hb : MemLp (fun ξ : Space3 =>
      (((lapSym ξ * (lapSym ξ + μ)⁻¹ : ℝ) : ℂ)) * (ftL2 g : Space3 → ℂ) ξ) 2 volume := by
    refine memLp_bdd_mul (Lp.memLp (ftL2 g)) ?_ 1 zero_le_one fun ξ => ?_
    · exact (Complex.continuous_ofReal.comp
        (((continuous_const.mul (continuous_norm.pow 2)).mul
          (Continuous.inv₀ ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
            fun ξ => ne_of_gt (add_pos_of_nonneg_of_pos (lapSym_nonneg ξ) hμ))))).aestronglyMeasurable
    · have hl := lapSym_nonneg ξ
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (inv_nonneg.mpr (by linarith)))]
      rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  refine hb.ae_eq ?_
  filter_upwards [fourier_freeRes μ hμ g] with ξ hξ
  rw [hξ]; push_cast; ring

private lemma freeRes_apply_eq (μ : ℝ) (hμ : 0 < μ) (g : L2Space) :
    freeLap (freeRes μ hμ g) + (μ : ℂ) • freeRes μ hμ g = g := by
  apply (ftL2).injective
  apply Lp.ext_iff.mpr
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (ftL2 (freeLap (freeRes μ hμ g))) ((μ : ℂ) • ftL2 (freeRes μ hμ g)),
    Lp.coeFn_smul (μ : ℂ) (ftL2 (freeRes μ hμ g)),
    fourier_freeLap (freeRes_inH2 μ hμ g), fourier_freeRes μ hμ g] with ξ ha hs hfl hfr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs
  rw [ha, hs, hfl, hfr]
  have hpos : (lapSym ξ + μ : ℝ) ≠ 0 := by linarith [lapSym_nonneg ξ]
  have hposC : ((lapSym ξ : ℂ) + (μ : ℂ)) ≠ 0 := by exact_mod_cast hpos
  have h1 : (((lapSym ξ + μ)⁻¹ : ℝ) : ℂ) = ((lapSym ξ : ℂ) + (μ : ℂ))⁻¹ := by push_cast; rfl
  rw [h1]
  calc (lapSym ξ : ℂ) * (((lapSym ξ : ℂ) + (μ : ℂ))⁻¹ * (ftL2 g : Space3 → ℂ) ξ) +
        (μ : ℂ) * (((lapSym ξ : ℂ) + (μ : ℂ))⁻¹ * (ftL2 g : Space3 → ℂ) ξ)
      = (((lapSym ξ : ℂ) + (μ : ℂ)) * ((lapSym ξ : ℂ) + (μ : ℂ))⁻¹) * (ftL2 g : Space3 → ℂ) ξ := by ring
    _ = (ftL2 g : Space3 → ℂ) ξ := by rw [mul_inv_cancel₀ hposC, one_mul]

private lemma freeRes_mom_sq_le (μ : ℝ) (hμ : 0 < μ) (g : L2Space)
    {w : Fin 3 → L2Space} (hw : ∀ j, HasMomentum j (freeRes μ hμ g) (w j)) :
    ∑ j : Fin 3, ‖w j‖ ^ 2 ≤ (4 * μ)⁻¹ * ‖g‖ ^ 2 := by
  have hnorm : ∀ j : Fin 3, ‖w j‖ ^ 2 =
      ∫ ξ : Space3, freqCoord j ξ ^ 2 * (lapSym ξ + μ)⁻¹ ^ 2 * ‖(ftL2 g : Space3 → ℂ) ξ‖ ^ 2 := by
    intro j
    rw [← ftL2.norm_map (w j), l2_norm_sq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hasMomentum_iff_fourier j _ _).mp (hw j), fourier_freeRes μ hμ g]
      with ξ hm hfr
    rw [hm, hfr, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← mul_assoc]
  have hgi : Integrable (fun ξ : Space3 => ‖(ftL2 g : Space3 → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp (ftL2 g)).integrable_norm_pow (by norm_num)
  have hji : ∀ j : Fin 3, Integrable (fun ξ : Space3 =>
      freqCoord j ξ ^ 2 * (lapSym ξ + μ)⁻¹ ^ 2 * ‖(ftL2 g : Space3 → ℂ) ξ‖ ^ 2) volume := by
    intro j
    refine (hgi.const_mul (4 * μ)⁻¹).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (((continuous_const.mul (PiLp.continuous_apply 2 _ j)).pow 2).mul
        ((Continuous.inv₀ ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
          fun x => ne_of_gt (add_pos_of_nonneg_of_pos (lapSym_nonneg x) (by positivity))).pow 2)).aestronglyMeasurable.mul
        hgi.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hl := lapSym_nonneg ξ
      have hf := freqCoord_sq_le j ξ
      have hd : 0 < (lapSym ξ + μ) ^ 2 := sq_pos_of_pos (by linarith)
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hd]
      have h4 : 4 * μ * freqCoord j ξ ^ 2 ≤ (lapSym ξ + μ) ^ 2 := by
        nlinarith [sq_nonneg (lapSym ξ - μ)]
      calc freqCoord j ξ ^ 2 = (4 * μ)⁻¹ * (4 * μ * freqCoord j ξ ^ 2) := by
            field_simp
        _ ≤ (4 * μ)⁻¹ * (lapSym ξ + μ) ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
  simp_rw [hnorm]
  rw [← integral_finsetSum _ fun j _ => hji j]
  have hle : ∫ ξ : Space3, ∑ j : Fin 3,
      freqCoord j ξ ^ 2 * (lapSym ξ + μ)⁻¹ ^ 2 * ‖(ftL2 g : Space3 → ℂ) ξ‖ ^ 2 ≤
      ∫ ξ : Space3, (4 * μ)⁻¹ * ‖(ftL2 g : Space3 → ℂ) ξ‖ ^ 2 := by
    refine integral_mono (integrable_finsetSum _ fun j _ => hji j) (hgi.const_mul _) fun ξ => ?_
    simp only [← Finset.sum_mul, ← lapSym_eq_sum]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hl := lapSym_nonneg ξ
    have hd : 0 < (lapSym ξ + μ) ^ 2 := sq_pos_of_pos (by linarith)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hd]
    have h4 : 4 * μ * lapSym ξ ≤ (lapSym ξ + μ) ^ 2 := by nlinarith [sq_nonneg (lapSym ξ - μ)]
    calc lapSym ξ = (4 * μ)⁻¹ * (4 * μ * lapSym ξ) := by field_simp
      _ ≤ (4 * μ)⁻¹ * (lapSym ξ + μ) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  refine hle.trans_eq ?_
  rw [integral_const_mul, ← ftL2.norm_map g]
  congr 1
  exact (l2_norm_sq_integral (ftL2 g)).symm

private lemma resSym_temperate :
    (fun ξ : Space3 => (lapSym ξ + 1)⁻¹).HasTemperateGrowth := by
  let L : Space3 →L[ℝ] Space3 := (2 * π) • ContinuousLinearMap.id ℝ Space3
  have hg := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space3 (-1 : ℝ)).comp
    L.hasTemperateGrowth
  have hfeq : (fun ξ : Space3 => (lapSym ξ + 1)⁻¹) =
      ((fun x : Space3 => (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ∘ L) := by
    ext ξ
    simp only [Function.comp_apply, L, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos pi_pos), Real.rpow_neg_one, lapSym]
    congr 1; ring
  rwa [hfeq]

private lemma freeRes_one_schwartz (ψ : 𝓢(Space3, ℂ)) :
    ∃ φ : 𝓢(Space3, ℂ), φ.toLp 2 volume = freeRes 1 zero_lt_one (ψ.toLp 2 volume) := by
  let φ : 𝓢(Space3, ℂ) := (fourierEquiv ℂ 𝓢(Space3, ℂ)).symm
    (smulLeftCLM ℂ (fun ξ : Space3 => (lapSym ξ + 1)⁻¹) (𝓕 ψ))
  refine ⟨φ, ?_⟩
  apply (ftL2).injective
  apply Lp.ext_iff.mpr
  rw [ftL2_toLp]
  have hφ : 𝓕 φ = smulLeftCLM ℂ (fun ξ : Space3 => (lapSym ξ + 1)⁻¹) (𝓕 ψ) :=
    (fourierEquiv ℂ 𝓢(Space3, ℂ)).apply_symm_apply _
  rw [hφ]
  filter_upwards [schwartz_toLp_ae (smulLeftCLM ℂ (fun ξ => (lapSym ξ + 1)⁻¹) (𝓕 ψ)),
    fourier_freeRes 1 zero_lt_one (ψ.toLp 2 volume),
    (ftL2_toLp ψ) ▸ schwartz_toLp_ae (𝓕 ψ)] with ξ h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply resSym_temperate, Complex.real_smul]

private lemma schwartz_dense_H2 {u : L2Space} (hu : InSobolevH2 u) :
    ∃ φ : ℕ → 𝓢(Space3, ℂ),
      Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 u) ∧
      Tendsto (fun n => freeLap ((φ n).toLp 2 volume)) atTop (𝓝 (freeLap u)) := by
  let g : L2Space := freeLap u + (1 : ℂ) • u
  have hug : freeRes 1 zero_lt_one g = u := by
    apply (ftL2).injective
    apply Lp.ext_iff.mpr
    filter_upwards [fourier_freeRes 1 zero_lt_one g,
      (show ftL2 g = ftL2 (freeLap u) + (1 : ℂ) • ftL2 u by simp [g, map_add]) ▸
        Lp.coeFn_add (ftL2 (freeLap u)) ((1 : ℂ) • ftL2 u),
      fourier_freeLap hu] with ξ hfr ha hfl
    simp only [one_smul, Pi.add_apply] at ha
    rw [hfr, ha, hfl]
    have hpos : ((lapSym ξ : ℂ) + 1) ≠ 0 := by exact_mod_cast (show lapSym ξ + 1 ≠ 0 by linarith [lapSym_nonneg ξ])
    have h1 : (((lapSym ξ + 1)⁻¹ : ℝ) : ℂ) = ((lapSym ξ : ℂ) + 1)⁻¹ := by push_cast; rfl
    rw [h1]
    calc ((lapSym ξ : ℂ) + 1)⁻¹ * ((lapSym ξ : ℂ) * (ftL2 u : Space3 → ℂ) ξ + (ftL2 u : Space3 → ℂ) ξ)
        = (((lapSym ξ : ℂ) + 1)⁻¹ * ((lapSym ξ : ℂ) + 1)) * (ftL2 u : Space3 → ℂ) ξ := by ring
      _ = (ftL2 u : Space3 → ℂ) ξ := by rw [inv_mul_cancel₀ hpos, one_mul]
  have hd : DenseRange (toLpCLM ℂ (E := Space3) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ ψ : 𝓢(Space3, ℂ), ‖ψ.toLp 2 volume - g‖ < ((n : ℝ) + 1)⁻¹ := fun n => by
    obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := Metric.mem_closure_iff.mp (hd g) ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨ψ, by change dist g (ψ.toLp 2 volume) < _ at hψ; rwa [dist_eq_norm, norm_sub_rev] at hψ⟩
  choose ψ hψ using hex
  have hψt : Tendsto (fun n => (ψ n).toLp 2 volume) atTop (𝓝 g) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (hψ n).le)
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  choose φ hφ using fun n => freeRes_one_schwartz (ψ n)
  have hφt : Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 u) := by
    simp_rw [hφ, ← hug]
    exact ((freeRes 1 zero_lt_one).continuous.tendsto g).comp hψt
  refine ⟨φ, hφt, ?_⟩
  have hfl_eq : ∀ n, freeLap ((φ n).toLp 2 volume) = (ψ n).toLp 2 volume - (φ n).toLp 2 volume := by
    intro n; rw [hφ]
    have := freeRes_apply_eq 1 zero_lt_one ((ψ n).toLp 2 volume)
    simp only [Complex.ofReal_one, one_smul] at this
    exact eq_sub_of_add_eq this
  simp_rw [hfl_eq]
  have : freeLap u = g - u := by simp [g]
  rw [this]; exact hψt.sub hφt

private lemma schwartz_dense_H1 {u : L2Space} {w : Fin 3 → L2Space}
    (hw : ∀ j, HasMomentum j u (w j)) :
    ∃ φ : ℕ → 𝓢(Space3, ℂ),
      Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 u) ∧
      ∀ j : Fin 3, Tendsto
        (fun n => (((-Complex.I) • (∂_{stdBasis j} (φ n))).toLp 2 volume)) atTop (𝓝 (w j)) := by
  let uμ : ℕ → L2Space := fun n => (((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) u
  have hdom : ∀ f : L2Space,
      Tendsto (fun n : ℕ => (((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) f)
        atTop (𝓝 f) := fun f => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n : ℕ =>
        ∫ ξ : Space3, ‖(((lapSym ξ * (lapSym ξ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) *
          (ftL2 f : Space3 → ℂ) ξ‖ ^ 2) atTop (𝓝 0) := by
      have hbound : Integrable (fun ξ : Space3 => ‖(ftL2 f : Space3 → ℂ) ξ‖ ^ 2) volume :=
        (Lp.memLp (ftL2 f)).integrable_norm_pow (by norm_num)
      have htd := tendsto_integral_of_dominated_convergence
        (F := fun (n : ℕ) (ξ : Space3) => ‖((lapSym ξ * (lapSym ξ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) * (ftL2 f : Space3 → ℂ) ξ‖ ^ 2)
        (fun ξ => ‖(ftL2 f : Space3 → ℂ) ξ‖ ^ 2)
        (fun n : ℕ => by
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hc0 : Continuous (fun x : Space3 => ((lapSym x * (lapSym x + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              ((continuous_const.mul (continuous_norm.pow 2)).mul
                (Continuous.inv₀ ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)
                  fun x => ne_of_gt (add_pos_of_nonneg_of_pos (lapSym_nonneg x) hn1)))
          exact (hc0.aestronglyMeasurable.mul (Lp.memLp (ftL2 f)).aestronglyMeasurable).norm.pow 2)
        hbound
        (fun n : ℕ => Eventually.of_forall fun ξ => by
          have hl := lapSym_nonneg ξ
          have hpos : 0 < lapSym ξ + ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hl (inv_nonneg.mpr hpos.le))]
          have h1 : lapSym ξ * (lapSym ξ + ((n : ℝ) + 1))⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (mul_nonneg hl (inv_nonneg.mpr hpos.le)) h1))
        (Eventually.of_forall fun ξ => by
          have h1 : Tendsto (fun n : ℕ => (lapSym ξ + ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_left _ (lapSym ξ)
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          have h2 : Tendsto (fun n : ℕ =>
              (lapSym ξ * (lapSym ξ + ((n : ℝ) + 1))⁻¹) ^ 2 * ‖(ftL2 f : Space3 → ℂ) ξ‖ ^ 2)
              atTop (𝓝 0) := by
            simpa using (((tendsto_const_nhds.mul h1).pow 2).mul tendsto_const_nhds)
          refine h2.congr fun n => ?_
          have hl := lapSym_nonneg ξ
          have hnn : 0 ≤ lapSym ξ + ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hl (inv_nonneg.mpr hnn))]
          ring)
      simpa using htd
    have heq : ∀ n : ℕ,
        ‖(((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) f - f‖ ^ 2 =
        ∫ ξ : Space3, ‖(((lapSym ξ * (lapSym ξ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) *
          (ftL2 f : Space3 → ℂ) ξ‖ ^ 2 := fun n => by
      let d := (((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) f - f
      rw [← ftL2.norm_map d]
      have hfd : (ftL2 d : Space3 → ℂ) =ᵐ[volume] fun ξ =>
          -((((lapSym ξ * (lapSym ξ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) * (ftL2 f : Space3 → ℂ) ξ) := by
        have hsub : ftL2 d = (((n : ℝ) + 1) : ℂ) • ftL2 (freeRes ((n : ℝ) + 1) (by positivity) f) - ftL2 f := by
          simp [d, map_sub, map_smul]
        rw [hsub]
        filter_upwards [Lp.coeFn_sub (((n : ℝ) + 1 : ℂ) • ftL2 (freeRes ((n : ℝ) + 1) (by positivity) f)) (ftL2 f),
          Lp.coeFn_smul (((n : ℝ) + 1) : ℂ) (ftL2 (freeRes ((n : ℝ) + 1) (by positivity) f)),
          fourier_freeRes ((n : ℝ) + 1) (by positivity) f] with ξ hs hsm hfr
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs hsm
        rw [hs, hsm, hfr]
        have hpos : (lapSym ξ + ((n : ℝ) + 1) : ℝ) ≠ 0 := by linarith [lapSym_nonneg ξ]
        have hposC : ((lapSym ξ : ℂ) + ((n : ℝ) + 1)) ≠ 0 := by exact_mod_cast hpos
        have hinv : (((lapSym ξ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) = ((lapSym ξ : ℂ) + ((n : ℝ) + 1))⁻¹ := by push_cast; rfl
        rw [hinv, show (((lapSym ξ * (lapSym ξ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) = (lapSym ξ : ℂ) * ((lapSym ξ : ℂ) + ((n : ℝ) + 1))⁻¹ by push_cast; rfl]
        field_simp [hposC]; ring
      rw [l2_norm_sq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hfd] with ξ hξ; rw [hξ, norm_neg]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hsq.congr fun n => (heq n).symm)
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have huμ_H2 : ∀ n, InSobolevH2 (uμ n) := fun n => by
    rw [inSobolevH2_iff_fourier]; dsimp only [uμ]; rw [map_smul]
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (((inSobolevH2_iff_fourier _).mp (freeRes_inH2 ((n : ℝ) + 1) hn0 u)).const_mul
      (((n : ℝ) + 1) : ℂ)).ae_eq (by
        filter_upwards [Lp.coeFn_smul (((n : ℝ) + 1) : ℂ)
          (ftL2 (freeRes ((n : ℝ) + 1) hn0 u))] with ξ hξ
        simp only [Pi.smul_apply, smul_eq_mul] at hξ ⊢; rw [hξ]; ring)
  have huμ_mom : ∀ n j, HasMomentum j (uμ n)
      ((((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) (w j)) := fun n j => by
    rw [hasMomentum_iff_fourier]; dsimp only [uμ]; rw [map_smul, map_smul]
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    filter_upwards [Lp.coeFn_smul (((n : ℝ) + 1) : ℂ) (ftL2 (freeRes ((n : ℝ) + 1) hn0 (w j))),
      Lp.coeFn_smul (((n : ℝ) + 1) : ℂ) (ftL2 (freeRes ((n : ℝ) + 1) hn0 u)),
      fourier_freeRes ((n : ℝ) + 1) hn0 (w j),
      fourier_freeRes ((n : ℝ) + 1) hn0 u,
      (hasMomentum_iff_fourier j u (w j)).mp (hw j)] with ξ s1 s2 r1 r2 hm
    simp only [Pi.smul_apply, smul_eq_mul] at s1 s2; rw [s1, s2, r1, r2, hm]; ring
  have hexφ : ∀ n : ℕ, ∃ φ : 𝓢(Space3, ℂ),
      ‖φ.toLp 2 volume - uμ n‖ < ((n : ℝ) + 1)⁻¹ ∧
      ∀ j : Fin 3, ‖((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume -
        (((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) (w j)‖ < ((n : ℝ) + 1)⁻¹ := by
    intro n
    obtain ⟨seq, hs1, hs2⟩ := schwartz_dense_H2 (huμ_H2 n)
    have hsm : ∀ j : Fin 3, Tendsto
        (fun k => ((-Complex.I) • (∂_{stdBasis j} (seq k))).toLp 2 volume) atTop
        (𝓝 ((((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) (w j))) := fun j => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd : ∀ k, ‖((-Complex.I) • (∂_{stdBasis j} (seq k))).toLp 2 volume -
          (((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) (w j)‖ ^ 2 ≤
          ‖(seq k).toLp 2 volume - uμ n‖ * ‖freeLap ((seq k).toLp 2 volume) - freeLap (uμ n)‖ := by
        intro k
        let dk := (seq k).toLp 2 volume - uμ n
        let wk : Fin 3 → L2Space := fun i =>
          ((-Complex.I) • (∂_{stdBasis i} (seq k))).toLp 2 volume -
            (((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) (w i)
        have hdk_H2 : InSobolevH2 dk := by
          rw [inSobolevH2_iff_fourier]
          have h1 := (inSobolevH2_iff_fourier ((seq k).toLp 2 volume)).mp
            ⟨_, fun a b => (((-Complex.I) • ∂_{stdBasis b} ((-Complex.I) • ∂_{stdBasis a} (seq k))).toLp 2 volume),
             fun a => hasMomentum_schwartz a (seq k), fun a b => hasMomentum_schwartz b _⟩
          have h2 := (inSobolevH2_iff_fourier (uμ n)).mp (huμ_H2 n)
          refine (h1.sub h2).ae_eq ?_
          have : ftL2 dk = ftL2 ((seq k).toLp 2 volume) - ftL2 (uμ n) := map_sub (ftL2) _ _
          rw [this]
          filter_upwards [Lp.coeFn_sub (ftL2 ((seq k).toLp 2 volume)) (ftL2 (uμ n))] with ξ hξ
          simp only [Pi.sub_apply] at hξ ⊢; rw [hξ, mul_sub]
        have hfl_sub : freeLap dk = freeLap ((seq k).toLp 2 volume) - freeLap (uμ n) := by
          apply (ftL2).injective; apply Lp.ext_iff.mpr
          have hs1' := (inSobolevH2_iff_fourier ((seq k).toLp 2 volume)).mpr
            (by
              have := (inSobolevH2_iff_fourier ((seq k).toLp 2 volume)).mp
                ⟨_, fun a b => (((-Complex.I) • ∂_{stdBasis b} ((-Complex.I) • ∂_{stdBasis a} (seq k))).toLp 2 volume),
                 fun a => hasMomentum_schwartz a (seq k), fun a b => hasMomentum_schwartz b _⟩
              exact this)
          rw [show ftL2 (freeLap ((seq k).toLp 2 volume) - freeLap (uμ n)) =
            ftL2 (freeLap ((seq k).toLp 2 volume)) - ftL2 (freeLap (uμ n)) from
            map_sub (ftL2) _ _]
          filter_upwards [fourier_freeLap hdk_H2, fourier_freeLap hs1', fourier_freeLap (huμ_H2 n),
            Lp.coeFn_sub (ftL2 (freeLap ((seq k).toLp 2 volume))) (ftL2 (freeLap (uμ n))),
            (show ftL2 dk = ftL2 ((seq k).toLp 2 volume) - ftL2 (uμ n) from
              map_sub (ftL2) _ _) ▸
              Lp.coeFn_sub (ftL2 ((seq k).toLp 2 volume)) (ftL2 (uμ n))] with ξ e0 e1 e2 es ed
          simp only [Pi.sub_apply] at es ed; rw [e0, es, e1, e2, ed, mul_sub]
        have hwk : ∀ i, HasMomentum i dk (wk i) := fun i =>
          hasMomentum_sub (hasMomentum_schwartz i (seq k)) (huμ_mom n i)
        have hid := inner_freeLap_eq_mom_sq hdk_H2 hwk
        have hsum_le : ∑ i : Fin 3, ‖wk i‖ ^ 2 ≤ ‖dk‖ * ‖freeLap dk‖ := by
          have h1 : (∑ i : Fin 3, ‖wk i‖ ^ 2 : ℝ) = ‖(⟪dk, freeLap dk⟫ : ℂ)‖ := by
            rw [hid, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          rw [h1]; exact norm_inner_le_norm dk (freeLap dk)
        rw [← hfl_sub]
        exact (Finset.single_le_sum (fun i _ => sq_nonneg ‖wk i‖) (Finset.mem_univ j)).trans hsum_le
      have hprod : Tendsto (fun k =>
          Real.sqrt (‖(seq k).toLp 2 volume - uμ n‖ *
            ‖freeLap ((seq k).toLp 2 volume) - freeLap (uμ n)‖)) atTop (𝓝 0) := by
        have h00 : Tendsto (fun k => ‖(seq k).toLp 2 volume - uμ n‖ *
            ‖freeLap ((seq k).toLp 2 volume) - freeLap (uμ n)‖) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hs1).mul
            (tendsto_iff_norm_sub_tendsto_zero.mp hs2)
        have hs0 := (Real.continuous_sqrt.tendsto 0).comp h00
        rw [Real.sqrt_zero] at hs0
        exact hs0.congr fun _ => rfl
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun k => by exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <| Real.sqrt_le_sqrt (hbd k)) hprod
    have hev : ∀ᶠ k in atTop,
        ‖(seq k).toLp 2 volume - uμ n‖ < ((n : ℝ) + 1)⁻¹ ∧
        ∀ j : Fin 3, ‖((-Complex.I) • (∂_{stdBasis j} (seq k))).toLp 2 volume -
          (((n : ℝ) + 1) : ℂ) • freeRes ((n : ℝ) + 1) (by positivity) (w j)‖ < ((n : ℝ) + 1)⁻¹ :=
      ((tendsto_iff_norm_sub_tendsto_zero.mp hs1).eventually (gt_mem_nhds (by positivity))).and
        (eventually_all.mpr fun j =>
          (tendsto_iff_norm_sub_tendsto_zero.mp (hsm j)).eventually (gt_mem_nhds (by positivity)))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨seq k, hk⟩
  choose φ hφ1 hφ2 using hexφ
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨φ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_, fun j =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  · refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_sub_le_norm_sub_add_norm_sub _ (uμ n) _).trans
        (add_le_add (hφ1 n).le le_rfl)) ?_
    simpa [uμ] using hinv.add (tendsto_iff_norm_sub_tendsto_zero.mp (hdom u))
  · refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hφ2 n j).le le_rfl)) ?_
    simpa using hinv.add (tendsto_iff_norm_sub_tendsto_zero.mp (hdom (w j)))

private lemma integral_deriv_vanish {F : Space3 → ℂ} (j : Fin 3)
    (hF : ContDiff ℝ 1 F) (hi : Integrable F volume)
    (hdi : Integrable (fun x : Space3 => fderiv ℝ F x (stdBasis j)) volume) :
    ∫ x : Space3, fderiv ℝ F x (stdBasis j) = 0 := by
  have hdiff : ∀ t : ℝ, t ≠ 0 →
      (t : ℂ)⁻¹ * (∫ x : Space3, (F (x + t • stdBasis j) - F x)) = 0 := fun t _ => by
    rw [integral_sub (hi.comp_add_right (t • stdBasis j)) hi,
      integral_add_right_eq_self F (t • stdBasis j), sub_self, mul_zero]
  have hlim : Tendsto (fun n : ℕ =>
      ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)⁻¹ *
        ∫ x : Space3, (F (x + ((n : ℝ) + 1)⁻¹ • stdBasis j) - F x))
      atTop (𝓝 (∫ x : Space3, fderiv ℝ F x (stdBasis j))) := by
    let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hδpos : ∀ n, 0 < δ n := fun n => by positivity
    have hδ0 : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrew : ∀ n, (((δ n : ℝ) : ℂ))⁻¹ *
        (∫ x : Space3, (F (x + δ n • stdBasis j) - F x)) =
        ∫ s in (0 : ℝ)..(1 : ℝ), ∫ x : Space3,
          fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j) := by
      intro n
      have hftc : ∀ x : Space3, (((δ n : ℝ) : ℂ))⁻¹ * (F (x + δ n • stdBasis j) - F x) =
          ∫ s in (0 : ℝ)..(1 : ℝ), fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j) := by
        intro x
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun r : ℝ => F (x + (r * δ n) • stdBasis j))
              (δ n • fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j)) s := fun s _ => by
          have hg : HasDerivAt (fun r : ℝ => x + (r * δ n) • stdBasis j)
              (δ n • stdBasis j) s := by
            simpa using ((hasDerivAt_id s).mul_const (δ n)).smul_const (stdBasis j) |>.const_add x
          have hcp := (hF.differentiable one_ne_zero (x + (s * δ n) • stdBasis j)).hasFDerivAt.comp_hasDerivAt s hg
          rw [map_smul] at hcp
          exact hcp
        have hint : IntervalIntegrable
            (fun s : ℝ => δ n • fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j))
            volume 0 1 := by
          have hc0 : Continuous (fun s : ℝ => fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j)) :=
            ((hF.continuous_fderiv one_ne_zero).comp
              (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply
              continuous_const
          exact (hc0.const_smul (δ n)).intervalIntegrable 0 1
        have hiv := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
        simp only [one_mul, zero_mul, zero_smul, add_zero, Complex.real_smul] at hiv
        rw [intervalIntegral.integral_const_mul] at hiv
        have hnc : ((δ n : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδpos n).ne'
        rw [← hiv, inv_mul_cancel_left₀ hnc]
      have hprod : Integrable (Function.uncurry fun (x : Space3) (s : ℝ) =>
          fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j))
          (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
        have hcont : Continuous (Function.uncurry fun (x : Space3) (s : ℝ) =>
            fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j)) :=
          ((hF.continuous_fderiv one_ne_zero).comp
            (continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const))).clm_apply
            continuous_const
        rw [integrable_prod_iff' hcont.aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun s => by simpa [Function.uncurry] using hdi.comp_add_right ((s * δ n) • stdBasis j), ?_⟩
        have hcn : ∀ s : ℝ, ∫ x : Space3,
            ‖fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j)‖ =
            ∫ x : Space3, ‖fderiv ℝ F x (stdBasis j)‖ := fun s =>
          integral_add_right_eq_self (fun x => ‖fderiv ℝ F x (stdBasis j)‖) _
        simp_rw [Function.uncurry, hcn]; exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      rw [← integral_const_mul]
      simp_rw [hftc, intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_integral_swap hprod
    refine (tendsto_congr hrew).mpr ?_
    have hshift : ∀ n (s : ℝ),
        ∫ x : Space3, fderiv ℝ F (x + (s * δ n) • stdBasis j) (stdBasis j) =
          ∫ x : Space3, fderiv ℝ F x (stdBasis j) := fun n s =>
      integral_add_right_eq_self (fun x : Space3 => fderiv ℝ F x (stdBasis j))
        ((s * δ n) • stdBasis j)
    simp_rw [hshift, intervalIntegral.integral_const, sub_zero, one_smul]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => (hdiff ((n : ℝ) + 1)⁻¹ (by positivity)).symm)

private lemma hardy_schwartz (φ : 𝓢(Space3, ℂ)) :
    (∫⁻ x : Space3, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖ ^ 2) ∂volume) ≤
      ENNReal.ofReal (4 * ∑ j : Fin 3, ‖((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume‖ ^ 2) := by
  have hreg : ∀ ε : ℝ, 0 < ε →
      ∫ x : Space3, ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
        4 * ∑ j : Fin 3, ‖((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume‖ ^ 2 := by
    intro ε hε
    let d : Space3 → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
    have hd_pos : ∀ x, 0 < d x := fun x => by dsimp only [d]; positivity
    have hd_ge : ∀ x, ε ^ 2 ≤ d x := fun x => by dsimp only [d]; linarith [sq_nonneg ‖x‖]
    have hdiv : ∀ j : Fin 3,
        ∫ x : Space3,
          (((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
            2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) = 0 := by
      intro j
      let F : Space3 → ℝ := fun x => (x j / d x) * ‖φ x‖ ^ 2
      have hhd : ∀ x : Space3, HasDerivAt (fun t : ℝ => d (x + t • stdBasis j)) (2 * x j) 0 := by
        intro x
        have heq : (fun t : ℝ => d (x + t • stdBasis j)) =
            fun t => ‖x‖ ^ 2 + 2 * (x j) * t + t ^ 2 + ε ^ 2 := by
          ext t; simp only [d, norm_sq_space3]
          have hsb : ∀ k : Fin 3, (x + t • stdBasis j) k = x k + t * (if k = j then 1 else 0) := by
            intro k; simp [stdBasis, PiLp.single_apply, eq_comm]
          simp only [hsb, Fin.sum_univ_three]
          fin_cases j <;> simp <;> ring
        rw [heq]
        have hd0 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * x j * t + t ^ 2 + ε ^ 2)
            (0 + 2 * x j * 1 + ↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 + 0) 0 :=
          (((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
            ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x j))).add
            ((hasDerivAt_id (0 : ℝ)).pow 2)).add (hasDerivAt_const (0 : ℝ) (ε ^ 2))
        exact hd0.congr_deriv (by norm_num)
      have hhφ : ∀ x : Space3, HasDerivAt (fun t : ℝ => ‖φ (x + t • stdBasis j)‖ ^ 2)
          (2 * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) 0 := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => φ (x + t • stdBasis j)) ((∂_{stdBasis j} φ) x) 0 := by
          have hg : HasDerivAt (fun t : ℝ => x + t • stdBasis j) (stdBasis j) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const (stdBasis j) |>.const_add x
          have hf0 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • stdBasis j) := by
            simpa using (φ.smooth 1 |>.differentiable one_ne_zero x).hasFDerivAt
          exact hf0.comp_hasDerivAt 0 hg
        have hns : (fun t : ℝ => ‖φ (x + t • stdBasis j)‖ ^ 2) =
            fun t => (φ (x + t • stdBasis j)).re ^ 2 + (φ (x + t • stdBasis j)).im ^ 2 := by
          ext t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns]
        have hre : HasDerivAt (fun t : ℝ => (φ (x + t • stdBasis j)).re)
            (((∂_{stdBasis j} φ) x).re) 0 :=
          (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1)
        have him : HasDerivAt (fun t : ℝ => (φ (x + t • stdBasis j)).im)
            (((∂_{stdBasis j} φ) x).im) 0 :=
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1)
        have hri : HasDerivAt (fun t : ℝ => (φ (x + t • stdBasis j)).re ^ 2 + (φ (x + t • stdBasis j)).im ^ 2)
            (↑(2 : ℕ) * (φ (x + (0 : ℝ) • stdBasis j)).re ^ (2 - 1) * ((∂_{stdBasis j} φ) x).re +
              ↑(2 : ℕ) * (φ (x + (0 : ℝ) • stdBasis j)).im ^ (2 - 1) * ((∂_{stdBasis j} φ) x).im) 0 :=
          (hre.pow 2).add (him.pow 2)
        refine hri.congr_deriv ?_
        simp only [zero_smul, add_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im, Nat.cast_ofNat]
        ring
      have hderF : ∀ x : Space3, fderiv ℝ (fun y => (F y : ℂ)) x (stdBasis j) =
          ((((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
            2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re : ℝ) : ℂ) := by
        intro x
        have hxj : HasDerivAt (fun t : ℝ => (x + t • stdBasis j) j) 1 0 := by
          have : (fun t : ℝ => (x + t • stdBasis j) j) = fun t => x j + t := by
            ext t; simp [stdBasis]
          rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
        have hq : HasDerivAt (fun t : ℝ => (x + t • stdBasis j) j / d (x + t • stdBasis j))
            ((d x - 2 * x j ^ 2) / d x ^ 2) 0 := by
          refine (hxj.div (hhd x) (by simpa using (hd_pos x).ne')).congr_deriv ?_
          simp only [zero_smul, add_zero]; ring
        have hprod : HasDerivAt (fun t : ℝ => F (x + t • stdBasis j))
            (((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
              (x j / d x) * (2 * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re)) 0 := by
          refine (hq.mul (hhφ x)).congr_deriv ?_
          simp only [zero_smul, add_zero]
        have hcd : ContDiff ℝ 1 (fun y : Space3 => (F y : ℂ)) := by
          refine Complex.ofRealCLM.contDiff.comp ?_
          have hcd_d : ContDiff ℝ 1 d :=
            (contDiff_norm_sq ℝ).add contDiff_const
          have hcd_q : ContDiff ℝ 1 (fun y : Space3 => y j / d y) :=
            ((EuclideanSpace.proj j).contDiff).div hcd_d fun y => (hd_pos y).ne'
          have hcd_n : ContDiff ℝ 1 (fun y : Space3 => ‖φ y‖ ^ 2) := by
            have : (fun y : Space3 => ‖φ y‖ ^ 2) =
                fun y => (φ y).re ^ 2 + (φ y).im ^ 2 := by
              ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            rw [this]
            exact ((Complex.reCLM.contDiff.comp (φ.smooth 1)).pow 2).add
              ((Complex.imCLM.contDiff.comp (φ.smooth 1)).pow 2)
          exact hcd_q.mul hcd_n
        have hcomp : HasDerivAt (fun t : ℝ => (F (x + t • stdBasis j) : ℂ))
            (fderiv ℝ (fun y => (F y : ℂ)) x (stdBasis j)) 0 := by
          have hg : HasDerivAt (fun t : ℝ => x + t • stdBasis j) (stdBasis j) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const (stdBasis j) |>.const_add x
          have hf0 : HasFDerivAt (fun y : Space3 => (F y : ℂ)) (fderiv ℝ (fun y : Space3 => (F y : ℂ)) x) (x + (0 : ℝ) • stdBasis j) := by simpa using (hcd.differentiable one_ne_zero x).hasFDerivAt
          exact hf0.comp_hasDerivAt 0 hg
        have hcomp2 : HasDerivAt (fun t : ℝ => (F (x + t • stdBasis j) : ℂ))
            ((((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
              2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re : ℝ) : ℂ) 0 := by
          refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hprod).congr_deriv ?_
          simp only [Complex.ofRealCLM_apply]; push_cast; ring
        exact hcomp.unique hcomp2
      have hcdFC : ContDiff ℝ 1 (fun y : Space3 => (F y : ℂ)) := by
        refine Complex.ofRealCLM.contDiff.comp ?_
        have hcd_n : ContDiff ℝ 1 (fun y : Space3 => ‖φ y‖ ^ 2) := by
          have : (fun y : Space3 => ‖φ y‖ ^ 2) = fun y => (φ y).re ^ 2 + (φ y).im ^ 2 := by
            ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [this]
          exact ((Complex.reCLM.contDiff.comp (φ.smooth 1)).pow 2).add
            ((Complex.imCLM.contDiff.comp (φ.smooth 1)).pow 2)
        exact (((EuclideanSpace.proj j).contDiff).div
          ((contDiff_norm_sq ℝ).add contDiff_const) fun y => (hd_pos y).ne').mul hcd_n
      have hxj_bd : ∀ x : Space3, |x j| / d x ≤ (2 * ε)⁻¹ := fun x => by
        have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        rw [div_le_iff₀ (hd_pos x)]
        have h2 : 2 * ε * |x j| ≤ d x := by
          dsimp only [d]; nlinarith [sq_nonneg (‖x‖ - ε), abs_nonneg (x j)]
        calc |x j| = (2 * ε)⁻¹ * (2 * ε * |x j|) := by field_simp
          _ ≤ (2 * ε)⁻¹ * d x := mul_le_mul_of_nonneg_left h2 (by positivity)
      have hφ2i : Integrable (fun x : Space3 => ‖φ x‖ ^ 2) volume :=
        (φ.memLp 2 volume).integrable_norm_pow (by norm_num)
      have hiF : Integrable (fun y : Space3 => (F y : ℂ)) volume := by
        refine (hφ2i.const_mul (2 * ε)⁻¹).mono' hcdFC.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        simp only [F, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (hd_pos x), abs_of_nonneg (sq_nonneg ‖φ x‖)]
        exact mul_le_mul_of_nonneg_right (hxj_bd x) (sq_nonneg ‖φ x‖)
      have hdiF : Integrable (fun x : Space3 =>
          fderiv ℝ (fun y => (F y : ℂ)) x (stdBasis j)) volume := by
        have hbd_int : Integrable (fun x : Space3 =>
            (ε ^ 2)⁻¹ * ‖φ x‖ ^ 2 + 2 * (2 * ε)⁻¹ * (‖φ x‖ * ‖(∂_{stdBasis j} φ) x‖)) volume :=
          (hφ2i.const_mul _).add
            (((φ.memLp 2 volume).norm.integrable_mul
              ((∂_{stdBasis j} φ).memLp 2 volume).norm).const_mul _)
        refine hbd_int.mono'
          (((hcdFC.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [hderF x, Complex.norm_real]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖φ x‖), abs_div,
            abs_of_pos (sq_pos_of_pos (hd_pos x))]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hxj2 : x j ^ 2 ≤ d x := by
            have : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
            dsimp only [d]; nlinarith [sq_abs (x j), abs_nonneg (x j)]
          have habs : |d x - 2 * x j ^ 2| ≤ d x := abs_le.mpr ⟨by linarith [sq_nonneg (x j)], by linarith [sq_nonneg (x j)]⟩
          calc |d x - 2 * x j ^ 2| / d x ^ 2 ≤ d x / d x ^ 2 :=
                div_le_div_of_nonneg_right habs (sq_nonneg _)
            _ = (d x)⁻¹ := by rw [sq, div_mul_cancel_left₀ (hd_pos x).ne']
            _ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hε) (hd_ge x)
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_div,
            abs_of_pos (hd_pos x)]
          have hre_le : |(starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re| ≤
              ‖φ x‖ * ‖(∂_{stdBasis j} φ) x‖ :=
            (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hxj_bd x) two_pos.le) hre_le
            (abs_nonneg _) (by positivity)
      have hz0 := integral_deriv_vanish j hcdFC hiF hdiF
      simp_rw [hderF] at hz0
      have hz := congr_arg Complex.re hz0
      rw [integral_complex_ofReal] at hz
      simpa using hz
    have hφ2i : Integrable (fun x : Space3 => ‖φ x‖ ^ 2) volume :=
      (φ.memLp 2 volume).integrable_norm_pow (by norm_num)
    have h1i : Integrable (fun x : Space3 => ‖φ x‖ ^ 2 / d x) volume := by
      refine (hφ2i.const_mul (ε ^ 2)⁻¹).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact ((φ.continuous.norm.pow 2).div
          ((continuous_norm.pow 2).add continuous_const) fun y => (hd_pos y).ne').aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hd_pos x).le),
          div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hε) (hd_ge x)) (sq_nonneg _)
    have hti : ∀ j : Fin 3, Integrable (fun x : Space3 =>
        ((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
          2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) volume := by
      intro j
      refine Integrable.add ?_ ?_
      · refine (hφ2i.const_mul (ε ^ 2)⁻¹).mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((((continuous_norm.pow 2).add continuous_const).sub
            ((PiLp.continuous_apply 2 _ j).pow 2 |>.const_mul 2)).div
            (((continuous_norm.pow 2).add continuous_const).pow 2)
            (fun y => pow_ne_zero 2 (hd_pos y).ne') |>.mul
            (φ.continuous.norm.pow 2)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖φ x‖), abs_div,
            abs_of_pos (sq_pos_of_pos (hd_pos x))]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hxj2 : x j ^ 2 ≤ d x := by
            have : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
            dsimp only [d]; nlinarith [sq_abs (x j), abs_nonneg (x j)]
          calc |d x - 2 * x j ^ 2| / d x ^ 2 ≤ d x / d x ^ 2 :=
                div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (x j)]⟩) (sq_nonneg _)
            _ = (d x)⁻¹ := by rw [sq, div_mul_cancel_left₀ (hd_pos x).ne']
            _ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hε) (hd_ge x)
      · refine (((φ.memLp 2 volume).norm.integrable_mul
            ((∂_{stdBasis j} φ).memLp 2 volume).norm).const_mul (2 * (2 * ε)⁻¹)).mono' ?_
          (Eventually.of_forall fun x => ?_)
        · have hc : Continuous (fun y : Space3 =>
              2 * (y j / d y) * (starRingEnd ℂ (φ y) * (∂_{stdBasis j} φ) y).re) :=
            (continuous_const.mul ((PiLp.continuous_apply 2 _ j).div
              ((continuous_norm.pow 2).add continuous_const) fun y => (hd_pos y).ne')).mul
              (Complex.continuous_re.comp ((continuous_star.comp φ.continuous).mul
                (∂_{stdBasis j} φ).continuous))
          exact hc.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_div,
            abs_of_pos (hd_pos x)]
          have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
          have hxb : |x j| / d x ≤ (2 * ε)⁻¹ := by
            rw [div_le_iff₀ (hd_pos x)]
            have h2 : 2 * ε * |x j| ≤ d x := by dsimp only [d]; nlinarith [sq_nonneg (‖x‖ - ε), abs_nonneg (x j)]
            calc |x j| = (2 * ε)⁻¹ * (2 * ε * |x j|) := by field_simp
              _ ≤ (2 * ε)⁻¹ * d x := mul_le_mul_of_nonneg_left h2 (by positivity)
          have hrb : |(starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re| ≤
              ‖φ x‖ * ‖(∂_{stdBasis j} φ) x‖ :=
            (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hxb hrb (abs_nonneg _) (by positivity)) zero_le_two
    have hsum0 : ∫ x : Space3, ∑ j : Fin 3,
        (((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
          2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) = 0 := by
      rw [integral_finsetSum _ fun j _ => hti j]; exact Finset.sum_eq_zero fun j _ => hdiv j
    have hpw : ∀ x : Space3,
        ‖φ x‖ ^ 2 / d x ≤
          (1 / 2) * (‖φ x‖ ^ 2 / d x) +
            2 * ∑ j : Fin 3, ‖(∂_{stdBasis j} φ) x‖ ^ 2 +
            ∑ j : Fin 3, (((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
              2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) := by
      intro x
      have hfirst : ∑ j : Fin 3, ((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 =
          ((‖x‖ ^ 2 + 3 * ε ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 := by
        rw [← Finset.sum_mul]; congr 1
        have hns := norm_sq_space3 x
        simp only [Fin.sum_univ_three] at hns ⊢
        dsimp only [d]; field_simp [(hd_pos x).ne']; linarith
      have hge1 : ‖φ x‖ ^ 2 / d x ≤ ((‖x‖ ^ 2 + 3 * ε ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 := by
        have : 1 / d x ≤ (‖x‖ ^ 2 + 3 * ε ^ 2) / d x ^ 2 := by
          rw [div_le_div_iff₀ (hd_pos x) (sq_pos_of_pos (hd_pos x))]
          dsimp only [d]; nlinarith [sq_nonneg ε, sq_nonneg ‖x‖]
        calc ‖φ x‖ ^ 2 / d x = (1 / d x) * ‖φ x‖ ^ 2 := by ring
          _ ≤ ((‖x‖ ^ 2 + 3 * ε ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have hsec : -(∑ j : Fin 3,
          2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) ≤
          (1 / 2) * (‖φ x‖ ^ 2 / d x) + 2 * ∑ j : Fin 3, ‖(∂_{stdBasis j} φ) x‖ ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        have hterm : ∀ j : Fin 3,
            -(2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) ≤
              (1 / 2) * (x j ^ 2 * ‖φ x‖ ^ 2 / d x ^ 2) + 2 * ‖(∂_{stdBasis j} φ) x‖ ^ 2 := by
          intro j
          have hab : |2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re| ≤
              2 * (|x j| * ‖φ x‖ / d x) * ‖(∂_{stdBasis j} φ) x‖ := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_div, abs_of_pos (hd_pos x)]
            have hr : |(starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re| ≤
                ‖φ x‖ * ‖(∂_{stdBasis j} φ) x‖ :=
              (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
            calc 2 * (|x j| / d x) * |(starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re|
                ≤ 2 * (|x j| / d x) * (‖φ x‖ * ‖(∂_{stdBasis j} φ) x‖) :=
                  mul_le_mul_of_nonneg_left hr (by positivity)
              _ = 2 * (|x j| * ‖φ x‖ / d x) * ‖(∂_{stdBasis j} φ) x‖ := by ring
          have ham : 2 * (|x j| * ‖φ x‖ / d x) * ‖(∂_{stdBasis j} φ) x‖ ≤
              (1 / 2) * (x j ^ 2 * ‖φ x‖ ^ 2 / d x ^ 2) + 2 * ‖(∂_{stdBasis j} φ) x‖ ^ 2 := by
            have hsq : 0 ≤ ((1 / 2) * (|x j| * ‖φ x‖ / d x) - ‖(∂_{stdBasis j} φ) x‖) ^ 2 :=
              sq_nonneg _
            have ha2 : (|x j| * ‖φ x‖ / d x) ^ 2 = x j ^ 2 * ‖φ x‖ ^ 2 / d x ^ 2 := by
              rw [div_pow, mul_pow, sq_abs]
            nlinarith
          linarith [neg_le_abs (2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re)]
        refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        refine add_le_add_left ?_ _
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsumx : ∑ j : Fin 3, x j ^ 2 * ‖φ x‖ ^ 2 / d x ^ 2 =
            ‖x‖ ^ 2 * ‖φ x‖ ^ 2 / d x ^ 2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← norm_sq_space3]
        rw [hsumx]
        rw [div_le_div_iff₀ (sq_pos_of_pos (hd_pos x)) (hd_pos x)]
        have : ‖x‖ ^ 2 ≤ d x := by dsimp only [d]; linarith [sq_nonneg ε]
        calc ‖x‖ ^ 2 * ‖φ x‖ ^ 2 * d x ≤ d x * ‖φ x‖ ^ 2 * d x := by gcongr
          _ = ‖φ x‖ ^ 2 * d x ^ 2 := by ring
      rw [Finset.sum_add_distrib, hfirst]
      linarith
    have hdsum_i : Integrable (fun x : Space3 => ∑ j : Fin 3, ‖(∂_{stdBasis j} φ) x‖ ^ 2) volume :=
      integrable_finsetSum _ fun j _ =>
        ((∂_{stdBasis j} φ).memLp 2 volume).integrable_norm_pow (by norm_num)
    have h12i : Integrable (fun x : Space3 => (1 / 2 : ℝ) * (‖φ x‖ ^ 2 / d x) +
        2 * ∑ j : Fin 3, ‖(∂_{stdBasis j} φ) x‖ ^ 2) volume :=
      (h1i.const_mul (1 / 2)).add (hdsum_i.const_mul 2)
    have hsi : Integrable (fun x : Space3 => ∑ j : Fin 3,
        (((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
          2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re)) volume :=
      integrable_finsetSum _ fun j _ => hti j
    have hint_le : (∫ x, ‖φ x‖ ^ 2 / d x) ≤
        ∫ x, ((1 / 2 : ℝ) * (‖φ x‖ ^ 2 / d x) + 2 * ∑ j : Fin 3, ‖(∂_{stdBasis j} φ) x‖ ^ 2) +
          ∑ j : Fin 3, (((d x - 2 * x j ^ 2) / d x ^ 2) * ‖φ x‖ ^ 2 +
            2 * (x j / d x) * (starRingEnd ℂ (φ x) * (∂_{stdBasis j} φ) x).re) :=
      integral_mono h1i (h12i.add hsi) hpw
    rw [integral_add h12i hsi, hsum0, add_zero,
      integral_add (h1i.const_mul (1 / 2)) (hdsum_i.const_mul 2),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ =>
        ((∂_{stdBasis j} φ).memLp 2 volume).integrable_norm_pow (by norm_num)] at hint_le
    have hnorm_eq : ∀ j : Fin 3, ∫ x : Space3, ‖(∂_{stdBasis j} φ) x‖ ^ 2 =
        ‖((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume‖ ^ 2 := fun j => by
      let ψ : 𝓢(Space3, ℂ) := (-Complex.I) • (∂_{stdBasis j} φ)
      rw [l2_norm_sq_integral]
      refine integral_congr_ae ?_
      filter_upwards [schwartz_toLp_ae ψ] with x hx
      rw [hx]; simp [ψ]
    simp_rw [hnorm_eq] at hint_le
    linarith
  have hne0 : ∀ᵐ x : Space3 ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  let fn : ℕ → Space3 → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (‖φ x‖ ^ 2 / (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2))
  have hfn_le : ∀ n, ∫⁻ x, fn n x ∂volume ≤
      ENNReal.ofReal (4 * ∑ j : Fin 3, ‖((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume‖ ^ 2) := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hfi : Integrable (fun x : Space3 =>
        ‖φ x‖ ^ 2 / (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)) volume := by
      refine (((φ.memLp 2 volume).integrable_norm_pow (by norm_num)).const_mul
        ((((n : ℝ) + 1)⁻¹) ^ 2)⁻¹).mono'
        (((φ.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
          fun y => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖y‖) (sq_pos_of_pos hpos))).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖x‖])) (sq_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hreg _ hpos)
  have hmeas : ∀ n : ℕ, Measurable (fn n) := fun n => by
    have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ENNReal.measurable_ofReal.comp
      ((φ.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
        fun y => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖y‖) (sq_pos_of_pos hp))).measurable
  calc ∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖ ^ 2) ∂volume
      = ∫⁻ x, liminf (fun n => fn n x) atTop ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [hne0] with x hx
        have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
        have ht : Tendsto (fun n : ℕ => fn n x) atTop
            (𝓝 (ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x‖ ^ 2))) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have h0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) ^ 2) atTop (𝓝 0) := by
            simpa using ((tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2)
          have hdv := (tendsto_const_nhds (x := ‖φ x‖ ^ 2)).div
            ((tendsto_const_nhds (x := ‖x‖ ^ 2)).add h0) (by rw [add_zero]; exact hnx.ne')
          rwa [add_zero] at hdv
        exact ht.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, fn n x ∂volume) atTop := lintegral_liminf_le hmeas
    _ ≤ ENNReal.ofReal
          (4 * ∑ j : Fin 3, ‖((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume‖ ^ 2) :=
        liminf_le_of_frequently_le' (Eventually.of_forall hfn_le).frequently

private lemma hardy_H1 {u : L2Space} {w : Fin 3 → L2Space}
    (hw : ∀ j, HasMomentum j u (w j)) :
    MemLp (fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x) 2 volume ∧
    ∀ v : L2Space, (v =ᵐ[volume] fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x) →
      ‖v‖ ^ 2 ≤ 4 * ∑ j : Fin 3, ‖w j‖ ^ 2 := by
  obtain ⟨φ, hφu, hφw⟩ := schwartz_dense_H1 hw
  have hmeas_tend : TendstoInMeasure volume (fun n x => ((φ n).toLp 2 volume : Space3 → ℂ) x)
      atTop (u : Space3 → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hφu
  obtain ⟨sub, hsub_mono, hsub_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  have hae_φ : ∀ᵐ x : Space3 ∂volume,
      Tendsto (fun k => φ (sub k) x) atTop (𝓝 ((u : Space3 → ℂ) x)) := by
    filter_upwards [hsub_ae, ae_all_iff.mpr fun k => schwartz_toLp_ae (φ (sub k))] with x ht heq
    exact ht.congr fun k => heq k
  have hne0 : ∀ᵐ x : Space3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  let C : ℝ := 4 * ∑ j : Fin 3, ‖w j‖ ^ 2
  have hClim : Tendsto (fun k =>
      ENNReal.ofReal (4 * ∑ j : Fin 3,
        ‖((-Complex.I) • (∂_{stdBasis j} (φ (sub k)))).toLp 2 volume‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal C)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
        (((continuous_norm.tendsto _).comp ((hφw j).comp hsub_mono.tendsto_atTop)).pow 2)))
  have hlint : ∫⁻ x : Space3, ENNReal.ofReal (‖((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x‖ ^ 2)
      ∂volume ≤ ENNReal.ofReal C := by
    let gk : ℕ → Space3 → ℝ≥0∞ := fun k x => ENNReal.ofReal (‖φ (sub k) x‖ ^ 2 / ‖x‖ ^ 2)
    have hgk_m : ∀ k, AEMeasurable (gk k) volume := fun k =>
      (ENNReal.measurable_ofReal.comp
        ((φ (sub k)).continuous.norm.pow 2 |>.measurable.div
          (continuous_norm.pow 2).measurable)).aemeasurable
    calc ∫⁻ x, ENNReal.ofReal (‖((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x‖ ^ 2) ∂volume
        = ∫⁻ x, liminf (fun k => gk k x) atTop ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_φ, hne0] with x ht hx
          have hrew : ‖((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x‖ ^ 2 =
              ‖(u : Space3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow,
              inv_pow, div_eq_mul_inv, mul_comm]
          rw [hrew]
          have htk : Tendsto (fun k => gk k x) atTop
              (𝓝 (ENNReal.ofReal (‖(u : Space3 → ℂ) x‖ ^ 2 / ‖x‖ ^ 2))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (((ht.norm.pow 2).div_const (‖x‖ ^ 2)))
          exact htk.liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x, gk k x ∂volume) atTop := lintegral_liminf_le' hgk_m
      _ ≤ liminf (fun k => ENNReal.ofReal (4 * ∑ j : Fin 3,
            ‖((-Complex.I) • (∂_{stdBasis j} (φ (sub k)))).toLp 2 volume‖ ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k => hardy_schwartz (φ (sub k)))
      _ = ENNReal.ofReal C := hClim.liminf_eq
  have hasm : AEStronglyMeasurable
      (fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x) volume :=
    (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable.inv).aestronglyMeasurable.mul
      (Lp.memLp u).aestronglyMeasurable
  have hesn : eLpNorm (fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x) 2 volume ≤
      (ENNReal.ofReal C) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine (lintegral_congr_ae (Eventually.of_forall fun x => ?_)).trans_le hlint
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two]
  have hmem : MemLp (fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x) 2 volume :=
    ⟨hasm, lt_of_le_of_lt hesn (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)⟩
  refine ⟨hmem, fun v hv => ?_⟩
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hv_esn : eLpNorm (v : Space3 → ℂ) 2 volume ≤ ENNReal.ofReal (Real.sqrt C) := by
    rw [eLpNorm_congr_ae hv, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hC0 (by positivity)]
    exact hesn
  have hvn : ‖v‖ ≤ Real.sqrt C := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg C) hv_esn
  calc ‖v‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := sq_le_sq' (by linarith [norm_nonneg v, Real.sqrt_nonneg C]) hvn
    _ = C := Real.sq_sqrt hC0

open Classical in
private def coulombPot (u : L2Space) : L2Space :=
  if h : InMomentumDomain u then
    (hardy_H1 (fun j => Classical.choose_spec (h j))).1.toLp
      (fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x)
  else 0

private lemma coulombPot_ae {u : L2Space} (hu : InMomentumDomain u) :
    (coulombPot u : Space3 → ℂ) =ᵐ[volume]
      fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x := by
  unfold coulombPot; rw [dif_pos hu]
  exact (hardy_H1 (fun j => Classical.choose_spec (hu j))).1.coeFn_toLp

private lemma coulombPot_norm_sq_le {u : L2Space} {w : Fin 3 → L2Space}
    (hw : ∀ j, HasMomentum j u (w j)) :
    ‖coulombPot u‖ ^ 2 ≤ 4 * ∑ j : Fin 3, ‖w j‖ ^ 2 :=
  (hardy_H1 hw).2 (coulombPot u) (coulombPot_ae fun j => ⟨w j, hw j⟩)

private lemma inH2_to_inH1 {u : L2Space} (hu : InSobolevH2 u) : InMomentumDomain u := by
  rcases hu with ⟨w, _, hw, _⟩; exact fun j => ⟨w j, hw j⟩

private lemma hasCoulomb_iff {u h : L2Space} :
    HasCoulombHamiltonian u h ↔ InSobolevH2 u ∧ h = freeLap u + coulombPot u := by
  constructor
  · rintro ⟨w, w2, v, hw, hw2, hv, rfl⟩
    have hu : InSobolevH2 u := ⟨w, w2, hw, hw2⟩
    have hveq : v = coulombPot u := Lp.ext_iff.mpr (hv.trans (coulombPot_ae (inH2_to_inH1 hu)).symm)
    exact ⟨hu, by rw [freeLap_eq_sum hw hw2, hveq]⟩
  · rintro ⟨hu, rfl⟩
    have h1 := hu
    rcases hu with ⟨w, w2, hw, hw2⟩
    exact ⟨w, w2, coulombPot u, hw, hw2, coulombPot_ae (inH2_to_inH1 h1),
      by rw [freeLap_eq_sum hw hw2]⟩

private lemma hasCoulomb_unique {u h₁ h₂ : L2Space}
    (H1 : HasCoulombHamiltonian u h₁) (H2 : HasCoulombHamiltonian u h₂) : h₁ = h₂ :=
  (hasCoulomb_iff.mp H1).2.trans (hasCoulomb_iff.mp H2).2.symm

private lemma hasCoulomb_add {u₁ u₂ h₁ h₂ : L2Space}
    (H1 : HasCoulombHamiltonian u₁ h₁) (H2 : HasCoulombHamiltonian u₂ h₂) :
    HasCoulombHamiltonian (u₁ + u₂) (h₁ + h₂) := by
  rcases H1 with ⟨w₁, d₁, v₁, hw₁, hd₁, hv₁, rfl⟩
  rcases H2 with ⟨w₂, d₂, v₂, hw₂, hd₂, hv₂, rfl⟩
  refine ⟨fun j => w₁ j + w₂ j, fun j k => d₁ j k + d₂ j k, v₁ + v₂,
    fun j => hasMomentum_add (hw₁ j) (hw₂ j),
    fun j k => hasMomentum_add (hd₁ j k) (hd₂ j k), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add v₁ v₂, hv₁, hv₂, Lp.coeFn_add u₁ u₂] with x ha e1 e2 hu
    simp only [Pi.add_apply] at ha hu; rw [ha, e1, e2, hu, mul_add]
  · rw [Finset.sum_add_distrib]; abel

private lemma hasCoulomb_smul (c : ℂ) {u h : L2Space}
    (H : HasCoulombHamiltonian u h) : HasCoulombHamiltonian (c • u) (c • h) := by
  rcases H with ⟨w, d, v, hw, hd, hv, rfl⟩
  refine ⟨fun j => c • w j, fun j k => c • d j k, c • v,
    fun j => hasMomentum_smul c (hw j),
    fun j k => hasMomentum_smul c (hd j k), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c v, hv, Lp.coeFn_smul c u] with x hs e hu
    simp only [Pi.smul_apply, smul_eq_mul] at hs hu; rw [hs, e, hu]; ring
  · rw [smul_add, Finset.smul_sum]

private lemma hasCoulomb_sub {u₁ u₂ h₁ h₂ : L2Space}
    (H1 : HasCoulombHamiltonian u₁ h₁) (H2 : HasCoulombHamiltonian u₂ h₂) :
    HasCoulombHamiltonian (u₁ - u₂) (h₁ - h₂) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    hasCoulomb_add H1 (hasCoulomb_smul (-1) H2)

private lemma coulombPot_symm {u₁ u₂ : L2Space}
    (h1 : InMomentumDomain u₁) (h2 : InMomentumDomain u₂) :
    ⟪coulombPot u₁, u₂⟫ = ⟪u₁, coulombPot u₂⟫ := by
  rw [l2_inner_eq, l2_inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [coulombPot_ae h1, coulombPot_ae h2] with x e1 e2
  rw [e1, e2, map_mul, Complex.conj_ofReal]; ring

private lemma coulombPot_inner_re_nonneg {u : L2Space} (hu : InMomentumDomain u) :
    0 ≤ (⟪u, coulombPot u⟫).re := by
  rw [l2_inner_re_integral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [coulombPot_ae hu] with x heq
  rw [heq]
  have : starRingEnd ℂ ((u : Space3 → ℂ) x) * (((‖x‖⁻¹ : ℝ) : ℂ) * (u : Space3 → ℂ) x) =
      ((‖x‖⁻¹ : ℝ) : ℂ) * ((u : Space3 → ℂ) x * starRingEnd ℂ ((u : Space3 → ℂ) x)) := by ring
  rw [this, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (Complex.normSq_nonneg _)

private lemma hasCoulomb_symm {u₁ u₂ h₁ h₂ : L2Space}
    (H1 : HasCoulombHamiltonian u₁ h₁) (H2 : HasCoulombHamiltonian u₂ h₂) :
    ⟪h₁, u₂⟫ = ⟪u₁, h₂⟫ := by
  obtain ⟨hu₁, rfl⟩ := hasCoulomb_iff.mp H1
  obtain ⟨hu₂, rfl⟩ := hasCoulomb_iff.mp H2
  rw [inner_add_left, inner_add_right, inner_freeLap_symm hu₁ hu₂,
    coulombPot_symm (inH2_to_inH1 hu₁) (inH2_to_inH1 hu₂)]

private lemma hasCoulomb_mom_sq_le {u h : L2Space} {w : Fin 3 → L2Space}
    (H : HasCoulombHamiltonian u h) (hw : ∀ j, HasMomentum j u (w j)) :
    ∑ j : Fin 3, ‖w j‖ ^ 2 ≤ (⟪u, h⟫).re := by
  obtain ⟨hu, rfl⟩ := hasCoulomb_iff.mp H
  rw [inner_add_right, Complex.add_re, inner_freeLap_eq_mom_sq hu hw, Complex.ofReal_re]
  linarith [coulombPot_inner_re_nonneg (inH2_to_inH1 hu)]

private lemma hasCoulomb_shift_lower {u h : L2Space} (H : HasCoulombHamiltonian u h)
    {μ : ℝ} (_hμ : 0 < μ) : μ * ‖u‖ ≤ ‖h + (μ : ℂ) • u‖ := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · obtain ⟨hu, _⟩ := hasCoulomb_iff.mp H
    have hw := inH2_to_inH1 hu
    choose w hwm using hw
    have hnn : 0 ≤ (⟪u, h⟫).re :=
      (Finset.sum_nonneg fun j _ => sq_nonneg ‖w j‖).trans (hasCoulomb_mom_sq_le H hwm)
    have hre : μ * ‖u‖ ^ 2 ≤ (⟪u, h + (μ : ℂ) • u⟫).re := by
      rw [inner_add_right, inner_smul_right, Complex.add_re]
      have hμu : ((μ : ℂ) * ⟪u, u⟫).re = μ * ‖u‖ ^ 2 := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← l2_norm_sq_re]
      rw [hμu]; linarith
    have hcs : (⟪u, h + (μ : ℂ) • u⟫).re ≤ ‖u‖ * ‖h + (μ : ℂ) • u‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    nlinarith

private def potFreeResCLM (μ : ℝ) (hμ : 4 ≤ μ) : L2Space →L[ℂ] L2Space :=
  have hμpos : 0 < μ := by linarith
  LinearMap.mkContinuous
    { toFun := fun g => coulombPot (freeRes μ hμpos g)
      map_add' := fun f g => by
        have hf := inH2_to_inH1 (freeRes_inH2 μ hμpos f)
        have hg := inH2_to_inH1 (freeRes_inH2 μ hμpos g)
        have hfg := inH2_to_inH1 (freeRes_inH2 μ hμpos (f + g))
        apply Lp.ext_iff.mpr
        rw [map_add (freeRes μ hμpos)] at hfg ⊢
        filter_upwards [coulombPot_ae hfg, Lp.coeFn_add (coulombPot (freeRes μ hμpos f))
            (coulombPot (freeRes μ hμpos g)),
          coulombPot_ae hf, coulombPot_ae hg,
          Lp.coeFn_add (freeRes μ hμpos f) (freeRes μ hμpos g)] with x e0 ea ef eg er
        simp only [Pi.add_apply] at ea er; rw [e0, ea, ef, eg, er, mul_add]
      map_smul' := fun c f => by
        have hf := inH2_to_inH1 (freeRes_inH2 μ hμpos f)
        have hcf := inH2_to_inH1 (freeRes_inH2 μ hμpos (c • f))
        apply Lp.ext_iff.mpr
        rw [map_smul (freeRes μ hμpos)] at hcf ⊢
        filter_upwards [coulombPot_ae hcf, Lp.coeFn_smul c (coulombPot (freeRes μ hμpos f)),
          coulombPot_ae hf, Lp.coeFn_smul c (freeRes μ hμpos f)] with x e0 es ef er
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at es er ⊢
        rw [e0, es, ef, er]; ring }
    (1 / 2)
    (fun g => by
      have hw := inH2_to_inH1 (freeRes_inH2 μ hμpos g)
      choose w hwm using hw
      have hsq : ‖coulombPot (freeRes μ hμpos g)‖ ^ 2 ≤ ((1 / 2) * ‖g‖) ^ 2 := by
        calc ‖coulombPot (freeRes μ hμpos g)‖ ^ 2
            ≤ 4 * ∑ j : Fin 3, ‖w j‖ ^ 2 := coulombPot_norm_sq_le hwm
          _ ≤ 4 * ((4 * μ)⁻¹ * ‖g‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (freeRes_mom_sq_le μ hμpos g hwm) (by positivity)
          _ = μ⁻¹ * ‖g‖ ^ 2 := by field_simp
          _ ≤ 4⁻¹ * ‖g‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hμ) (sq_nonneg _)
          _ = ((1 / 2) * ‖g‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity))

private lemma potFreeResCLM_norm_lt_one (μ : ℝ) (hμ : 4 ≤ μ) :
    ‖potFreeResCLM μ hμ‖ < 1 := by
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2) fun g => ?_) (by norm_num)
  have hμ0 : 0 < μ := by linarith
  have hsq : ‖coulombPot (freeRes μ hμ0 g)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖g‖) ^ 2 := by
    choose w hwm using inH2_to_inH1 (freeRes_inH2 μ hμ0 g)
    have h1 := coulombPot_norm_sq_le hwm
    have h2 := freeRes_mom_sq_le μ hμ0 g hwm
    have h3 : 4 * ((4 * μ)⁻¹ * ‖g‖ ^ 2) = μ⁻¹ * ‖g‖ ^ 2 := by field_simp
    have h4 : μ⁻¹ ≤ (1 / 4 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hμ
    calc ‖coulombPot (freeRes μ hμ0 g)‖ ^ 2
        ≤ 4 * ((4 * μ)⁻¹ * ‖g‖ ^ 2) := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = μ⁻¹ * ‖g‖ ^ 2 := h3
      _ ≤ (1 / 4) * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = ((1 / 2 : ℝ) * ‖g‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private def coulombRes (μ : ℝ) (hμ : 4 ≤ μ) : L2Space →L[ℂ] L2Space :=
  let T := potFreeResCLM μ hμ
  let u : (L2Space →L[ℂ] L2Space)ˣ := Units.oneSub (-T) (by
    rw [norm_neg]; exact potFreeResCLM_norm_lt_one μ hμ)
  (freeRes μ (by linarith)).comp (↑u⁻¹ : L2Space →L[ℂ] L2Space)

private lemma coulombRes_spec (μ : ℝ) (hμ : 4 ≤ μ) (g : L2Space) :
    HasCoulombHamiltonian (coulombRes μ hμ g) (g - (μ : ℂ) • coulombRes μ hμ g) := by
  let T := potFreeResCLM μ hμ
  let u : (L2Space →L[ℂ] L2Space)ˣ := Units.oneSub (-T) (by
    rw [norm_neg]; exact potFreeResCLM_norm_lt_one μ hμ)
  let f : L2Space := (↑u⁻¹ : L2Space →L[ℂ] L2Space) g
  have huf : f + T f = g := by
    have h1 : ((u : L2Space →L[ℂ] L2Space) * (↑u⁻¹ : L2Space →L[ℂ] L2Space)) g = g := by
      rw [Units.mul_inv]; rfl
    have hu_eq : (u : L2Space →L[ℂ] L2Space) = 1 + T := by
      change 1 - (-T) = 1 + T; rw [sub_neg_eq_add]
    rw [hu_eq] at h1
    change ((1 + T) f) = g at h1
    rwa [add_apply, one_apply_eq_self] at h1
  have hcr : coulombRes μ hμ g = freeRes μ (by linarith) f := rfl
  rw [hasCoulomb_iff, hcr]
  refine ⟨freeRes_inH2 μ (by linarith) f, ?_⟩
  have hfl := freeRes_apply_eq μ (by linarith) f
  have hTf : T f = coulombPot (freeRes μ (by linarith) f) := rfl
  calc g - (μ : ℂ) • freeRes μ (by linarith) f
      = (f + T f) - (μ : ℂ) • freeRes μ (by linarith) f := by rw [huf]
    _ = ((freeLap (freeRes μ (by linarith) f) + (μ : ℂ) • freeRes μ (by linarith) f) +
          coulombPot (freeRes μ (by linarith) f)) - (μ : ℂ) • freeRes μ (by linarith) f := by
        rw [hfl, hTf]
    _ = freeLap (freeRes μ (by linarith) f) + coulombPot (freeRes μ (by linarith) f) := by abel

private lemma coulombRes_left_inv (μ : ℝ) (hμ : 4 ≤ μ) {u h : L2Space}
    (H : HasCoulombHamiltonian u h) : coulombRes μ hμ (h + (μ : ℂ) • u) = u := by
  let v := coulombRes μ hμ (h + (μ : ℂ) • u)
  have Hv := coulombRes_spec μ hμ (h + (μ : ℂ) • u)
  have Hdiff := hasCoulomb_sub Hv H
  have hlow := hasCoulomb_shift_lower Hdiff (show 0 < μ by linarith)
  have hzero : (h + (μ : ℂ) • u - (μ : ℂ) • v - h) + (μ : ℂ) • (v - u) = 0 := by
    rw [smul_sub]; abel
  rw [hzero, norm_zero] at hlow
  have hvn : ‖v - u‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hvn)

private lemma coulombRes_norm_le (μ : ℝ) (hμ : 4 ≤ μ) (g : L2Space) :
    ‖coulombRes μ hμ g‖ ≤ μ⁻¹ * ‖g‖ := by
  have hlow := hasCoulomb_shift_lower (coulombRes_spec μ hμ g) (show 0 < μ by linarith)
  rw [sub_add_cancel] at hlow
  rw [le_inv_mul_iff₀ (show 0 < μ by linarith)]
  exact hlow

private lemma coulombRes_selfAdjoint (μ : ℝ) (hμ : 4 ≤ μ) (f g : L2Space) :
    ⟪coulombRes μ hμ f, g⟫ = ⟪f, coulombRes μ hμ g⟫ := by
  have Hf := coulombRes_spec μ hμ f
  have Hg := coulombRes_spec μ hμ g
  have hsym := hasCoulomb_symm Hf Hg
  have h1 : ⟪f - (μ : ℂ) • coulombRes μ hμ f, coulombRes μ hμ g⟫ =
      ⟪f, coulombRes μ hμ g⟫ - (μ : ℂ) * ⟪coulombRes μ hμ f, coulombRes μ hμ g⟫ := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪coulombRes μ hμ f, g - (μ : ℂ) • coulombRes μ hμ g⟫ =
      ⟪coulombRes μ hμ f, g⟫ - (μ : ℂ) * ⟪coulombRes μ hμ f, coulombRes μ hμ g⟫ := by
    rw [inner_sub_right, inner_smul_right]
  rw [h1, h2] at hsym
  exact (sub_left_inj.mp hsym).symm

private lemma coulombRes_comm (μ₁ μ₂ : ℝ) (h₁ : 4 ≤ μ₁) (h₂ : 4 ≤ μ₂) :
    (coulombRes μ₁ h₁).comp (coulombRes μ₂ h₂) =
      (coulombRes μ₂ h₂).comp (coulombRes μ₁ h₁) := by
  refine ContinuousLinearMap.ext fun g => ?_
  simp only [ContinuousLinearMap.comp_apply]
  let u₁ := coulombRes μ₁ h₁ g
  let u₂ := coulombRes μ₂ h₂ g
  have hres : coulombRes μ₁ h₁ u₂ =
      coulombRes μ₁ h₁ (coulombRes μ₂ h₂ (g - (μ₁ : ℂ) • u₁ + (μ₁ : ℂ) • u₁)) := by
    simp [u₂]
  have _ := hres
  have H12 := coulombRes_spec μ₁ h₁ u₂
  have H21 := coulombRes_spec μ₂ h₂ u₁
  have Hlhs : HasCoulombHamiltonian (u₁ - u₂ - ((μ₂ - μ₁ : ℝ) : ℂ) • coulombRes μ₁ h₁ u₂)
      ((g - (μ₁ : ℂ) • u₁) - (g - (μ₂ : ℂ) • u₂) -
        ((μ₂ - μ₁ : ℝ) : ℂ) • (u₂ - (μ₁ : ℂ) • coulombRes μ₁ h₁ u₂)) :=
    hasCoulomb_sub (hasCoulomb_sub (coulombRes_spec μ₁ h₁ g) (coulombRes_spec μ₂ h₂ g))
      (hasCoulomb_smul ((μ₂ - μ₁ : ℝ) : ℂ) H12)
  have hid1 : u₁ - u₂ = ((μ₂ - μ₁ : ℝ) : ℂ) • coulombRes μ₁ h₁ u₂ := by
    have hlow := hasCoulomb_shift_lower Hlhs (show 0 < μ₁ by linarith)
    have hz : ((g - (μ₁ : ℂ) • u₁) - (g - (μ₂ : ℂ) • u₂) -
        ((μ₂ - μ₁ : ℝ) : ℂ) • (u₂ - (μ₁ : ℂ) • coulombRes μ₁ h₁ u₂)) +
        (μ₁ : ℂ) • (u₁ - u₂ - ((μ₂ - μ₁ : ℝ) : ℂ) • coulombRes μ₁ h₁ u₂) = 0 := by
      push_cast; module
    rw [hz, norm_zero] at hlow
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  have Hrhs : HasCoulombHamiltonian (u₂ - u₁ - ((μ₁ - μ₂ : ℝ) : ℂ) • coulombRes μ₂ h₂ u₁)
      ((g - (μ₂ : ℂ) • u₂) - (g - (μ₁ : ℂ) • u₁) -
        ((μ₁ - μ₂ : ℝ) : ℂ) • (u₁ - (μ₂ : ℂ) • coulombRes μ₂ h₂ u₁)) :=
    hasCoulomb_sub (hasCoulomb_sub (coulombRes_spec μ₂ h₂ g) (coulombRes_spec μ₁ h₁ g))
      (hasCoulomb_smul ((μ₁ - μ₂ : ℝ) : ℂ) H21)
  have hid2 : u₂ - u₁ = ((μ₁ - μ₂ : ℝ) : ℂ) • coulombRes μ₂ h₂ u₁ := by
    have hlow := hasCoulomb_shift_lower Hrhs (show 0 < μ₂ by linarith)
    have hz : ((g - (μ₂ : ℂ) • u₂) - (g - (μ₁ : ℂ) • u₁) -
        ((μ₁ - μ₂ : ℝ) : ℂ) • (u₁ - (μ₂ : ℂ) • coulombRes μ₂ h₂ u₁)) +
        (μ₂ : ℂ) • (u₂ - u₁ - ((μ₁ - μ₂ : ℝ) : ℂ) • coulombRes μ₂ h₂ u₁) = 0 := by
      push_cast; module
    rw [hz, norm_zero] at hlow
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  by_cases heq : μ₁ = μ₂
  · subst heq; rfl
  · have hne : ((μ₂ - μ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm heq))
    have hsum : ((μ₂ - μ₁ : ℝ) : ℂ) • (coulombRes μ₁ h₁ u₂ - coulombRes μ₂ h₂ u₁) = 0 := by
      rw [smul_sub, ← hid1]
      have : ((μ₂ - μ₁ : ℝ) : ℂ) • coulombRes μ₂ h₂ u₁ = -(u₂ - u₁) := by
        rw [hid2]; push_cast; module
      rw [this]; abel
    have h0 : coulombRes μ₁ h₁ u₂ - coulombRes μ₂ h₂ u₁ = 0 := (smul_eq_zero.mp hsum).resolve_left hne
    exact sub_eq_zero.mp h0

private def μSeq (n : ℕ) : ℝ := (n : ℝ) + 4

private lemma μSeq_ge4 (n : ℕ) : 4 ≤ μSeq n := by unfold μSeq; linarith

private lemma schwartz_inH2 (φ : 𝓢(Space3, ℂ)) : InSobolevH2 (φ.toLp 2 volume) :=
  ⟨fun j => ((-Complex.I) • (∂_{stdBasis j} φ)).toLp 2 volume,
   fun j k => ((-Complex.I) • (∂_{stdBasis k} ((-Complex.I) • (∂_{stdBasis j} φ)))).toLp 2 volume,
   fun j => hasMomentum_schwartz j φ,
   fun _ k => hasMomentum_schwartz k _⟩

private lemma yosida_approx_tendsto (g : L2Space) :
    Tendsto (fun n : ℕ => (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) g) atTop (𝓝 g) := by
  have hinH2 : ∀ u : L2Space, InSobolevH2 u →
      Tendsto (fun n : ℕ => (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) u) atTop (𝓝 u) := by
    intro u hu
    let h := freeLap u + coulombPot u
    have H : HasCoulombHamiltonian u h := hasCoulomb_iff.mpr ⟨hu, rfl⟩
    have hid : ∀ n, (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) u - u =
        -coulombRes (μSeq n) (μSeq_ge4 n) h := fun n => by
      have := coulombRes_left_inv (μSeq n) (μSeq_ge4 n) H
      rw [map_add, map_smul] at this
      calc (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) u - u
          = (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) u -
              (coulombRes (μSeq n) (μSeq_ge4 n) h +
                (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) u) := by rw [this]
        _ = -coulombRes (μSeq n) (μSeq_ge4 n) h := by abel
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => (μSeq n)⁻¹ * ‖h‖) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => (μSeq n)⁻¹ * ‖h‖) atTop (𝓝 (0 * ‖h‖)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul tendsto_const_nhds
      simpa using this
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [hid n, norm_neg]; exact coulombRes_norm_le _ _ h) hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hd : DenseRange (toLpCLM ℂ (E := Space3) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hd g) (ε / 3) (by positivity)
  change dist g (φ.toLp 2 volume) < ε / 3 at hφ
  rw [dist_eq_norm] at hφ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hinH2 (φ.toLp 2 volume) (schwartz_inH2 φ))
    (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖(μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) (g - φ.toLp 2 volume)‖ ≤
      ‖g - φ.toLp 2 volume‖ := by
    have hμp : 0 < μSeq n := by linarith [μSeq_ge4 n]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμp]
    calc μSeq n * ‖coulombRes (μSeq n) (μSeq_ge4 n) (g - φ.toLp 2 volume)‖
        ≤ μSeq n * ((μSeq n)⁻¹ * ‖g - φ.toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left (coulombRes_norm_le _ _ _) hμp.le
      _ = ‖g - φ.toLp 2 volume‖ := by field_simp
  have h2 := hN n hn; rw [dist_eq_norm] at h2
  have hdecomp : (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) g - g =
      (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) (g - φ.toLp 2 volume) +
      ((μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) (φ.toLp 2 volume) - φ.toLp 2 volume) +
      (φ.toLp 2 volume - g) := by
    rw [map_sub, smul_sub]; abel
  rw [hdecomp]
  have hfg : ‖φ.toLp 2 volume - g‖ < ε / 3 := by rwa [norm_sub_rev]
  linarith [norm_add_le
    ((μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) (g - φ.toLp 2 volume) +
      ((μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) (φ.toLp 2 volume) - φ.toLp 2 volume))
    (φ.toLp 2 volume - g),
    norm_add_le ((μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) (g - φ.toLp 2 volume))
      ((μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) (φ.toLp 2 volume) - φ.toLp 2 volume)]

private local instance instNormedAlgRatCLM : NormedAlgebra ℚ (L2Space →L[ℂ] L2Space) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private def yosidaH (n : ℕ) : L2Space →L[ℂ] L2Space :=
  (μSeq n : ℂ) • (1 - (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n))

private lemma yosidaH_adjoint (n : ℕ) : ContinuousLinearMap.adjoint (yosidaH n) = yosidaH n := by
  refine ContinuousLinearMap.ext fun g => ?_
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [yosidaH, smul_apply, sub_apply,
    one_apply_eq_self, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, Complex.conj_ofReal, coulombRes_selfAdjoint]

private lemma yosidaH_comm (n m : ℕ) : Commute (yosidaH n) (yosidaH m) := by
  change (yosidaH n).comp (yosidaH m) = (yosidaH m).comp (yosidaH n)
  have hc := coulombRes_comm (μSeq n) (μSeq m) (μSeq_ge4 n) (μSeq_ge4 m)
  refine ContinuousLinearMap.ext fun g => ?_
  simp only [yosidaH, ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, one_apply_eq_self, map_smul, map_sub]
  have hcg : coulombRes (μSeq n) (μSeq_ge4 n) (coulombRes (μSeq m) (μSeq_ge4 m) g) =
      coulombRes (μSeq m) (μSeq_ge4 m) (coulombRes (μSeq n) (μSeq_ge4 n) g) :=
    congr_arg (fun T : L2Space →L[ℂ] L2Space => T g) hc
  rw [hcg]; simp only [smul_sub, smul_smul]
  let a : ℂ := (μSeq n : ℂ)
  let b : ℂ := (μSeq m : ℂ)
  let Rn : L2Space := coulombRes (μSeq n) (μSeq_ge4 n) g
  let Rm : L2Space := coulombRes (μSeq m) (μSeq_ge4 m) g
  let Rmn : L2Space := coulombRes (μSeq m) (μSeq_ge4 m) Rn
  change (b * a) • g - (b * (a * a)) • Rn - ((b * (b * a)) • Rm - (b * (b * (a * a))) • Rmn) =
    (a * b) • g - (a * (b * b)) • Rm - ((a * (a * b)) • Rn - (a * (a * (b * b))) • Rmn)
  rw [show b * a = a * b by ring, show b * (a * a) = a * (a * b) by ring,
    show b * (a * b) = a * (b * b) by ring, show b * (a * (a * b)) = a * (a * (b * b)) by ring]
  abel

private lemma yosidaH_on_domain {u h : L2Space} (H : HasCoulombHamiltonian u h) (n : ℕ) :
    yosidaH n u = (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) h := by
  have hli := coulombRes_left_inv (μSeq n) (μSeq_ge4 n) H
  rw [map_add, map_smul] at hli
  simp only [yosidaH, smul_apply, sub_apply,
    one_apply_eq_self]
  have : u - (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) u =
      coulombRes (μSeq n) (μSeq_ge4 n) h := (eq_sub_of_add_eq hli).symm
  rw [this]

private def yosidaU (n : ℕ) (t : ℝ) : L2Space →L[ℂ] L2Space :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • yosidaH n)

private lemma yosidaU_zero (n : ℕ) : yosidaU n 0 = 1 := by
  simp [yosidaU, NormedSpace.exp_zero]

private lemma yosidaU_add (n : ℕ) (s t : ℝ) :
    yosidaU n (s + t) = yosidaU n s * yosidaU n t := by
  simp only [yosidaU]
  have hc : Commute ((-Complex.I * (s : ℂ)) • yosidaH n) ((-Complex.I * (t : ℂ)) • yosidaH n) :=
    (Commute.refl (yosidaH n)).smul_left _ |>.smul_right _
  rw [← NormedSpace.exp_add_of_commute hc]
  congr 1; push_cast; module

private lemma yosidaU_comm (n m : ℕ) (s t : ℝ) :
    Commute (yosidaU n s) (yosidaU m t) :=
  ((yosidaH_comm n m).smul_left _ |>.smul_right _).exp

private lemma yosidaU_adjoint (n : ℕ) (t : ℝ) :
    ContinuousLinearMap.adjoint (yosidaU n t) = yosidaU n (-t) := by
  have hadj : ContinuousLinearMap.adjoint (NormedSpace.exp ((-Complex.I * (t : ℂ)) • yosidaH n)) =
      NormedSpace.exp (ContinuousLinearMap.adjoint ((-Complex.I * (t : ℂ)) • yosidaH n)) :=
    NormedSpace.star_exp ((-Complex.I * (t : ℂ)) • yosidaH n)
  dsimp only [yosidaU]
  have hsm : ContinuousLinearMap.adjoint ((-Complex.I * (t : ℂ)) • yosidaH n) =
      star (-Complex.I * (t : ℂ)) • ContinuousLinearMap.adjoint (yosidaH n) :=
    star_smul (-Complex.I * (t : ℂ)) (yosidaH n)
  rw [hadj, hsm, yosidaH_adjoint]
  congr 1; simp

private lemma yosidaU_norm_eq (n : ℕ) (t : ℝ) (f : L2Space) :
    ‖yosidaU n t f‖ = ‖f‖ := by
  have hsq : ‖yosidaU n t f‖ ^ 2 = ‖f‖ ^ 2 := by
    have h1 : ⟪yosidaU n t f, yosidaU n t f⟫ = ⟪f, f⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, yosidaU_adjoint]
      change ⟪(yosidaU n (-t) * yosidaU n t) f, f⟫ = ⟪f, f⟫
      rw [← yosidaU_add, neg_add_cancel, yosidaU_zero]; rfl
    have := congr_arg Complex.re h1
    rwa [← l2_norm_sq_re, ← l2_norm_sq_re] at this
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma yosidaU_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (yosidaU n) ((-Complex.I) • (yosidaH n * yosidaU n t)) t := by
  have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • ((-Complex.I) • yosidaH n)))
      (NormedSpace.exp ((t : ℂ) • ((-Complex.I) • yosidaH n)) • ((-Complex.I) • yosidaH n)) (t : ℂ) :=
    hasDerivAt_exp_smul_const ((-Complex.I) • yosidaH n) (t : ℂ)
  have h2 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h3 : HasDerivAt (yosidaU n)
      ((1 : ℂ) • (NormedSpace.exp ((t : ℂ) • ((-Complex.I) • yosidaH n)) • ((-Complex.I) • yosidaH n))) t := by
    have heq : (fun z : ℂ => NormedSpace.exp (z • ((-Complex.I) • yosidaH n))) ∘ (fun r : ℝ => (r : ℂ)) =
        yosidaU n := by
      funext r; refine ContinuousLinearMap.ext fun f => ?_
      simp only [Function.comp_apply, yosidaU, smul_smul, mul_comm (r : ℂ) (-Complex.I)]
    rw [← heq]; exact h1.scomp t h2
  convert h3 using 1
  have hcomm : Commute (yosidaU n t) (yosidaH n) :=
    ((Commute.refl (yosidaH n)).smul_left (-Complex.I * (t : ℂ))).exp_left
  simp only [one_smul, smul_eq_mul, mul_smul_comm]
  congr 1
  have hteq : NormedSpace.exp ((t : ℂ) • ((-Complex.I) • yosidaH n)) = yosidaU n t := by
    simp only [yosidaU, smul_smul, mul_comm (t : ℂ) (-Complex.I)]
  rw [hteq]; exact hcomm.eq.symm

private lemma yosidaU_diff_bound {u h : L2Space} (H : HasCoulombHamiltonian u h)
    (n m : ℕ) (t : ℝ) :
    ‖yosidaU n t u - yosidaU m t u‖ ≤ |t| * ‖yosidaH n u - yosidaH m u‖ := by
  let g : ℝ → L2Space := fun s => yosidaU m (t - s) (yosidaU n s u)
  let g' : ℝ → L2Space := fun s =>
    (-Complex.I) • (yosidaU m (t - s) (yosidaU n s (yosidaH n u - yosidaH m u)))
  have hgd : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have hd1 : HasDerivAt (fun r : ℝ => yosidaU m (t - r))
        (Complex.I • (yosidaH m * yosidaU m (t - s))) s := by
      have hs1 : HasDerivAt (fun r : ℝ => t - r) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_sub t
      refine ((yosidaU_deriv m (t - s)).scomp s hs1).congr_deriv ?_
      simp
    have hd2 : HasDerivAt (fun r : ℝ => yosidaU n r)
        ((-Complex.I) • (yosidaH n * yosidaU n s)) s := yosidaU_deriv n s
    have hprod : HasDerivAt (fun r : ℝ => yosidaU m (t - r) * yosidaU n r)
        (Complex.I • (yosidaH m * yosidaU m (t - s)) * yosidaU n s +
          yosidaU m (t - s) * ((-Complex.I) • (yosidaH n * yosidaU n s))) s :=
      hd1.mul hd2
    have hev : HasDerivAt g
        (((ContinuousLinearMap.apply ℂ L2Space u).restrictScalars ℝ)
          (Complex.I • (yosidaH m * yosidaU m (t - s)) * yosidaU n s +
            yosidaU m (t - s) * ((-Complex.I) • (yosidaH n * yosidaU n s)))) s :=
      ((ContinuousLinearMap.apply ℂ L2Space u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hprod
    refine hev.congr_deriv ?_
    have hc1 : yosidaH n (yosidaU n s u) = yosidaU n s (yosidaH n u) := by
      have hc : Commute (yosidaH n) (yosidaU n s) :=
        ((Commute.refl (yosidaH n)).smul_right _).exp_right
      exact congr_arg (fun T : L2Space →L[ℂ] L2Space => T u) hc.eq
    have hc2 : yosidaH m (yosidaU m (t - s) (yosidaU n s u)) =
        yosidaU m (t - s) (yosidaU n s (yosidaH m u)) := by
      have hca : Commute (yosidaH m) (yosidaU m (t - s)) :=
        ((Commute.refl (yosidaH m)).smul_right _).exp_right
      have hcb : Commute (yosidaH m) (yosidaU n s) :=
        ((yosidaH_comm m n).smul_right _).exp_right
      calc yosidaH m (yosidaU m (t - s) (yosidaU n s u))
          = yosidaU m (t - s) (yosidaH m (yosidaU n s u)) :=
            congr_arg (fun T : L2Space →L[ℂ] L2Space => T (yosidaU n s u)) hca.eq
        _ = yosidaU m (t - s) (yosidaU n s (yosidaH m u)) := by
            congr 1; exact congr_arg (fun T : L2Space →L[ℂ] L2Space => T u) hcb.eq
    change (Complex.I • (yosidaH m * yosidaU m (t - s)) * yosidaU n s +
        yosidaU m (t - s) * ((-Complex.I) • (yosidaH n * yosidaU n s))) u = g' s
    simp only [g', add_apply, mul_apply_eq_comp, smul_apply, map_smul, map_sub, hc1, hc2]
    module
  have _ := H
  have hg'c : Continuous g' := by
    have hcU : ∀ k, Continuous (yosidaU k) := fun k =>
      NormedSpace.exp_continuous.comp
        (((continuous_const.mul Complex.continuous_ofReal)).smul continuous_const)
    have h1 : Continuous (fun s : ℝ => yosidaU m (t - s)) :=
      (hcU m).comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun s : ℝ => yosidaU n s (yosidaH n u - yosidaH m u)) :=
      (hcU n).clm_apply continuous_const
    exact (h1.clm_apply h2).const_smul (-Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hgd s) (hg'c.intervalIntegrable 0 t)
  have hgsub : g t - g 0 = yosidaU n t u - yosidaU m t u := by
    simp [g, yosidaU_zero]
  rw [← hgsub, ← hftc]
  have hnorm_g' : ∀ s : ℝ, ‖g' s‖ ≤ ‖yosidaH n u - yosidaH m u‖ := fun s => by
    simp only [g', norm_smul, norm_neg, Complex.norm_I, one_mul, yosidaU_norm_eq, le_rfl]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ‖yosidaH n u - yosidaH m u‖) fun s _ => hnorm_g' s
  simpa [mul_comm] using hle

private lemma yosidaU_cauchy (t : ℝ) (f : L2Space) :
    CauchySeq (fun n : ℕ => yosidaU n t f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hd : DenseRange (toLpCLM ℂ (E := Space3) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hd f) (ε / 3) (by positivity)
  change dist f (φ.toLp 2 volume) < ε / 3 at hφ
  rw [dist_eq_norm] at hφ
  let u := φ.toLp 2 volume
  let h := freeLap u + coulombPot u
  have H : HasCoulombHamiltonian u h := hasCoulomb_iff.mpr ⟨schwartz_inH2 φ, rfl⟩
  have hHc : CauchySeq (fun n => yosidaH n u) := by
    have ht : Tendsto (fun n => yosidaH n u) atTop (𝓝 h) := by
      simp_rw [yosidaH_on_domain H]; exact yosida_approx_tendsto h
    exact ht.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hHc (ε / (3 * (|t| + 1))) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖yosidaU n t (f - u)‖ < ε / 3 := by rw [yosidaU_norm_eq]; exact hφ
  have h2 : ‖yosidaU m t (u - f)‖ < ε / 3 := by rw [yosidaU_norm_eq, norm_sub_rev]; exact hφ
  have h3 : ‖yosidaU n t u - yosidaU m t u‖ < ε / 3 := by
    have hdH := hN n hn m hm; rw [dist_eq_norm] at hdH
    calc ‖yosidaU n t u - yosidaU m t u‖
        ≤ |t| * ‖yosidaH n u - yosidaH m u‖ := yosidaU_diff_bound H n m t
      _ ≤ (|t| + 1) * ‖yosidaH n u - yosidaH m u‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (|t| + 1) * (ε / (3 * (|t| + 1))) :=
          mul_lt_mul_of_pos_left hdH (by positivity)
      _ = ε / 3 := by field_simp
  have hdec : yosidaU n t f - yosidaU m t f =
      yosidaU n t (f - u) + (yosidaU n t u - yosidaU m t u) + yosidaU m t (u - f) := by
    simp only [map_sub]; abel
  rw [hdec]
  linarith [norm_add_le (yosidaU n t (f - u) + (yosidaU n t u - yosidaU m t u))
      (yosidaU m t (u - f)),
    norm_add_le (yosidaU n t (f - u)) (yosidaU n t u - yosidaU m t u)]

private lemma yosidaU_tendsto (t : ℝ) (f : L2Space) :
    ∃ g : L2Space, Tendsto (fun n : ℕ => yosidaU n t f) atTop (𝓝 g) :=
  cauchySeq_tendsto_of_complete (yosidaU_cauchy t f)

private def coulombUFun (t : ℝ) (f : L2Space) : L2Space :=
  Classical.choose (yosidaU_tendsto t f)

private lemma coulombUFun_tendsto (t : ℝ) (f : L2Space) :
    Tendsto (fun n : ℕ => yosidaU n t f) atTop (𝓝 (coulombUFun t f)) :=
  Classical.choose_spec (yosidaU_tendsto t f)

private lemma coulombUFun_zero (f : L2Space) : coulombUFun 0 f = f :=
  tendsto_nhds_unique (coulombUFun_tendsto 0 f) (by simp [yosidaU_zero])

private lemma coulombUFun_norm (t : ℝ) (f : L2Space) : ‖coulombUFun t f‖ = ‖f‖ :=
  tendsto_nhds_unique ((continuous_norm.tendsto _).comp (coulombUFun_tendsto t f))
    (by simpa only [Function.comp_def, yosidaU_norm_eq] using tendsto_const_nhds)

private lemma coulombUFun_add_vec (t : ℝ) (f g : L2Space) :
    coulombUFun t (f + g) = coulombUFun t f + coulombUFun t g :=
  tendsto_nhds_unique (coulombUFun_tendsto t (f + g))
    (by simpa only [map_add] using (coulombUFun_tendsto t f).add (coulombUFun_tendsto t g))

private lemma coulombUFun_smul (t : ℝ) (c : ℂ) (f : L2Space) :
    coulombUFun t (c • f) = c • coulombUFun t f :=
  tendsto_nhds_unique (coulombUFun_tendsto t (c • f))
    (by simpa only [map_smul] using (coulombUFun_tendsto t f).const_smul c)

private lemma coulombUFun_group (s t : ℝ) (f : L2Space) :
    coulombUFun (s + t) f = coulombUFun s (coulombUFun t f) := by
  refine tendsto_nhds_unique (coulombUFun_tendsto (s + t) f) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n, ‖yosidaU n (s + t) f - coulombUFun s (coulombUFun t f)‖ ≤
      ‖yosidaU n t f - coulombUFun t f‖ +
        ‖yosidaU n s (coulombUFun t f) - coulombUFun s (coulombUFun t f)‖ := fun n => by
    have hdec : yosidaU n (s + t) f - coulombUFun s (coulombUFun t f) =
        yosidaU n s (yosidaU n t f - coulombUFun t f) +
        (yosidaU n s (coulombUFun t f) - coulombUFun s (coulombUFun t f)) := by
      rw [yosidaU_add, mul_apply_eq_comp, map_sub]; abel
    rw [hdec]
    exact (norm_add_le _ _).trans (by rw [yosidaU_norm_eq])
  refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (coulombUFun_tendsto t f)).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (coulombUFun_tendsto s (coulombUFun t f)))

private def coulombU (t : ℝ) : L2Space ≃ₗᵢ[ℂ] L2Space where
  toFun := coulombUFun t
  map_add' := coulombUFun_add_vec t
  map_smul' := coulombUFun_smul t
  invFun := coulombUFun (-t)
  left_inv f := by rw [← coulombUFun_group, neg_add_cancel, coulombUFun_zero]
  right_inv f := by rw [← coulombUFun_group, add_neg_cancel, coulombUFun_zero]
  norm_map' := coulombUFun_norm t

set_option maxHeartbeats 400000 in
private lemma exists_coulombEvolution : ∃ U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space, IsCoulombEvolution U := by
  have hcont : ∀ f : L2Space, Continuous (fun t : ℝ => coulombU t f) := by
    intro f
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    have hd : DenseRange (toLpCLM ℂ (E := Space3) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
    obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hd f) (ε / 3) (by positivity)
    change dist f (φ.toLp 2 volume) < ε / 3 at hφ
    rw [dist_eq_norm] at hφ
    let u := φ.toLp 2 volume
    let h := freeLap u + coulombPot u
    have H : HasCoulombHamiltonian u h := hasCoulomb_iff.mpr ⟨schwartz_inH2 φ, rfl⟩
    have hlip : ∀ n (t₁ t₂ : ℝ),
        ‖yosidaU n t₁ u - yosidaU n t₂ u‖ ≤ |t₁ - t₂| * ‖h‖ := fun n t₁ t₂ => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => ((ContinuousLinearMap.apply ℂ L2Space u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
          (yosidaU_deriv n s))
        (((((continuous_const.mul
          (NormedSpace.exp_continuous.comp
            ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const))).clm_apply
          continuous_const)).const_smul (-Complex.I)).intervalIntegrable t₂ t₁)
      have hnb : ∀ s : ℝ,
          ‖(-Complex.I) • (yosidaH n (yosidaU n s u))‖ ≤ ‖h‖ := fun s => by
        have hc : Commute (yosidaH n) (yosidaU n s) :=
          ((Commute.refl (yosidaH n)).smul_right _).exp_right
        have heq : yosidaH n (yosidaU n s u) = yosidaU n s (yosidaH n u) :=
          congr_arg (fun T : L2Space →L[ℂ] L2Space => T u) hc.eq
        rw [heq, norm_smul, norm_neg, Complex.norm_I, one_mul, yosidaU_norm_eq,
          yosidaH_on_domain H]
        have hμp : 0 < μSeq n := by linarith [μSeq_ge4 n]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμp]
        calc μSeq n * ‖coulombRes (μSeq n) (μSeq_ge4 n) h‖
            ≤ μSeq n * ((μSeq n)⁻¹ * ‖h‖) :=
              mul_le_mul_of_nonneg_left (coulombRes_norm_le _ _ h) hμp.le
          _ = ‖h‖ := by field_simp
      have hftc' : (∫ s in t₂..t₁, (-Complex.I) • (yosidaH n (yosidaU n s u))) =
          yosidaU n t₁ u - yosidaU n t₂ u := hftc
      rw [← hftc']
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂) (b := t₁) (C := ‖h‖) fun s _ => hnb s
      rwa [mul_comm] at hle
    have hlipU : ∀ t₁ t₂ : ℝ, ‖coulombU t₁ u - coulombU t₂ u‖ ≤ |t₁ - t₂| * ‖h‖ := fun t₁ t₂ =>
      le_of_tendsto ((continuous_norm.tendsto _).comp
        ((coulombUFun_tendsto t₁ u).sub (coulombUFun_tendsto t₂ u)))
        (Eventually.of_forall fun n => hlip n t₁ t₂)
    refine ⟨ε / (3 * (‖h‖ + 1)), by positivity, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht; rw [dist_eq_norm]
    have hdec : coulombU t f - coulombU t₀ f =
        coulombU t (f - u) + (coulombU t u - coulombU t₀ u) + coulombU t₀ (u - f) := by
      simp only [map_sub]; abel
    rw [hdec]
    have h1 : ‖coulombU t (f - u)‖ < ε / 3 := by rw [LinearIsometryEquiv.norm_map]; exact hφ
    have h2 : ‖coulombU t₀ (u - f)‖ < ε / 3 := by rw [LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hφ
    have h3 : ‖coulombU t u - coulombU t₀ u‖ < ε / 3 := by
      calc ‖coulombU t u - coulombU t₀ u‖ ≤ |t - t₀| * ‖h‖ := hlipU t t₀
        _ ≤ |t - t₀| * (‖h‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (3 * (‖h‖ + 1))) * (‖h‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = ε / 3 := by field_simp
    linarith [norm_add_le (coulombU t (f - u) + (coulombU t u - coulombU t₀ u))
        (coulombU t₀ (u - f)),
      norm_add_le (coulombU t (f - u)) (coulombU t u - coulombU t₀ u)]
  have hfwd : ∀ u h : L2Space, HasCoulombHamiltonian u h →
      Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (coulombU t u - u))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • h)) := by
    intro u h H
    have hF : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, (-Complex.I) • coulombU s h)
        ((-Complex.I) • coulombU 0 h) 0 :=
      intervalIntegral.integral_hasDerivAt_right
        (((hcont h).const_smul (-Complex.I)).intervalIntegrable 0 0)
        (((hcont h).const_smul (-Complex.I)).stronglyMeasurableAtFilter volume (𝓝 0))
        ((hcont h).const_smul (-Complex.I)).continuousAt
    have hint_eq : ∀ t : ℝ, coulombU t u - u =
        ∫ s in (0 : ℝ)..t, (-Complex.I) • coulombU s h := by
      intro t
      have hn_eq : ∀ n, yosidaU n t u - u =
          ∫ s in (0 : ℝ)..t, (-Complex.I) • yosidaU n s (yosidaH n u) := fun n => by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => ((ContinuousLinearMap.apply ℂ L2Space u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
            (yosidaU_deriv n s))
          (((((continuous_const.mul
            (NormedSpace.exp_continuous.comp
              ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const))).clm_apply
            continuous_const)).const_smul (-Complex.I)).intervalIntegrable 0 t)
        have hftc' : (∫ s in (0 : ℝ)..t, (-Complex.I) • (yosidaH n (yosidaU n s u))) =
            yosidaU n t u - yosidaU n 0 u := hftc
        rw [yosidaU_zero, one_apply_eq_self] at hftc'
        rw [← hftc']
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hc : Commute (yosidaH n) (yosidaU n s) :=
          ((Commute.refl (yosidaH n)).smul_right _).exp_right
        have hcu : yosidaH n (yosidaU n s u) = yosidaU n s (yosidaH n u) :=
          congr_arg (fun T : L2Space →L[ℂ] L2Space => T u) hc.eq
        rw [hcu]
      have hHn : Tendsto (fun n => ‖yosidaH n u - h‖) atTop (𝓝 0) := by
        rw [← tendsto_iff_norm_sub_tendsto_zero]
        simp_rw [yosidaH_on_domain H]; exact yosida_approx_tendsto h
      have hdom : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
          (-Complex.I) • yosidaU n s (yosidaH n u)) atTop
          (𝓝 (∫ s in (0 : ℝ)..t, (-Complex.I) • coulombU s h)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => 2 * ‖h‖)
          (Eventually.of_forall fun n =>
            (((NormedSpace.exp_continuous.comp
              ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)).clm_apply
              continuous_const).const_smul (-Complex.I)).aestronglyMeasurable)
          (Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
            rw [norm_smul, norm_neg, Complex.norm_I, one_mul, yosidaU_norm_eq, yosidaH_on_domain H]
            have hμp : 0 < μSeq n := by linarith [μSeq_ge4 n]
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμp]
            have h1 : μSeq n * ‖coulombRes (μSeq n) (μSeq_ge4 n) h‖ ≤ ‖h‖ := by
              calc μSeq n * ‖coulombRes (μSeq n) (μSeq_ge4 n) h‖
                  ≤ μSeq n * ((μSeq n)⁻¹ * ‖h‖) :=
                    mul_le_mul_of_nonneg_left (coulombRes_norm_le _ _ h) hμp.le
                _ = ‖h‖ := by field_simp
            linarith [norm_nonneg h])
          intervalIntegrable_const
          (Eventually.of_forall fun s _ => by
            refine Tendsto.const_smul ?_ (-Complex.I)
            rw [tendsto_iff_norm_sub_tendsto_zero]
            have hsum0 : Tendsto (fun n => ‖yosidaH n u - h‖ + ‖yosidaU n s h - coulombU s h‖) atTop (𝓝 0) := by
              have := hHn.add (tendsto_iff_norm_sub_tendsto_zero.mp (coulombUFun_tendsto s h))
              rwa [add_zero] at this
            exact squeeze_zero (fun _ => norm_nonneg _)
              (fun n => by
                have : yosidaU n s (yosidaH n u) - coulombU s h =
                    yosidaU n s (yosidaH n u - h) + (yosidaU n s h - coulombU s h) := by
                  rw [map_sub]; abel
                rw [this]; exact (norm_add_le _ _).trans (by rw [yosidaU_norm_eq])) hsum0)
      exact tendsto_nhds_unique
        (((coulombUFun_tendsto t u).sub tendsto_const_nhds).congr fun n => hn_eq n) hdom
    have h0 : coulombU 0 h = h := coulombUFun_zero h
    rw [h0] at hF
    have hslope := hasDerivAt_iff_tendsto_slope.mp hF
    refine hslope.congr fun t => ?_
    simp only [slope_def_module, intervalIntegral.integral_same, sub_zero, ← hint_eq t]
    rw [← Complex.ofReal_inv]; rfl
  have hres_comm : ∀ t : ℝ, ∀ f : L2Space,
      coulombRes 4 le_rfl (coulombU t f) = coulombU t (coulombRes 4 le_rfl f) := by
    intro t f
    have hcn : ∀ n, coulombRes 4 le_rfl (yosidaU n t f) = yosidaU n t (coulombRes 4 le_rfl f) := by
      intro n
      have hcH : Commute (coulombRes 4 le_rfl) (yosidaH n) := by
        change (coulombRes 4 le_rfl).comp (yosidaH n) = (yosidaH n).comp (coulombRes 4 le_rfl)
        have hc := coulombRes_comm 4 (μSeq n) le_rfl (μSeq_ge4 n)
        refine ContinuousLinearMap.ext fun g => ?_
        simp only [yosidaH, ContinuousLinearMap.comp_apply, smul_apply,
          sub_apply, one_apply_eq_self, map_smul, map_sub]
        have hcg : coulombRes 4 le_rfl (coulombRes (μSeq n) (μSeq_ge4 n) g) =
            coulombRes (μSeq n) (μSeq_ge4 n) (coulombRes 4 le_rfl g) :=
          congr_arg (fun T : L2Space →L[ℂ] L2Space => T g) hc
        rw [hcg]
      have hce : Commute (coulombRes 4 le_rfl) (yosidaU n t) :=
        Commute.exp_right (hcH.smul_right (-Complex.I * (t : ℂ)))
      exact congr_arg (fun T : L2Space →L[ℂ] L2Space => T f) hce.eq
    exact tendsto_nhds_unique
      (((coulombRes 4 le_rfl).continuous.tendsto _).comp (coulombUFun_tendsto t f))
      ((coulombUFun_tendsto t (coulombRes 4 le_rfl f)).congr fun n => (hcn n).symm)
  refine ⟨coulombU, ?_, ?_, hcont, fun u h => ⟨fun hlim => ?_, hfwd u h⟩⟩
  · exact LinearIsometryEquiv.ext fun f => coulombUFun_zero f
  · intro s t; exact LinearIsometryEquiv.ext fun f => coulombUFun_group s t f
  · have hL : Tendsto (fun t : ℝ => coulombRes 4 le_rfl (((t : ℂ)⁻¹) • (coulombU t u - u)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (coulombRes 4 le_rfl ((-Complex.I) • h))) :=
      ((coulombRes 4 le_rfl).continuous.tendsto _).comp hlim
    have hR : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) •
          (coulombU t (coulombRes 4 le_rfl u) - coulombRes 4 le_rfl u))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • (u - (4 : ℂ) • coulombRes 4 le_rfl u))) :=
      hfwd _ _ (coulombRes_spec 4 le_rfl u)
    have heq_fn : ∀ t : ℝ, coulombRes 4 le_rfl (((t : ℂ)⁻¹) • (coulombU t u - u)) =
        ((t : ℂ)⁻¹) • (coulombU t (coulombRes 4 le_rfl u) - coulombRes 4 le_rfl u) := fun t => by
      rw [map_smul, map_sub, hres_comm]
    have hid := tendsto_nhds_unique (hL.congr heq_fn) hR
    rw [map_smul] at hid
    have hni : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have heq2 : coulombRes 4 le_rfl h = u - (4 : ℂ) • coulombRes 4 le_rfl u :=
      smul_right_injective L2Space hni hid
    have hu_eq : u = coulombRes 4 le_rfl (h + (4 : ℂ) • u) := by
      rw [map_add, map_smul, heq2]; abel
    have Hspec := coulombRes_spec 4 le_rfl (h + (4 : ℂ) • u)
    rw [← hu_eq] at Hspec
    have h4eq : h + (4 : ℂ) • u - ((4 : ℝ) : ℂ) • u = h := by push_cast; abel
    rwa [h4eq] at Hspec

private lemma evolution_preserves_H {U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space} (hU : IsCoulombEvolution U)
    {u h : L2Space} (H : HasCoulombHamiltonian u h) (s : ℝ) :
    HasCoulombHamiltonian (U s u) (U s h) := by
  rw [← hU.2.2.2]
  have h0 := (hU.2.2.2 u h).mpr H
  have h1 := ((U s).continuous.tendsto _).comp h0
  rw [map_smul] at h1
  refine h1.congr fun t => ?_
  dsimp only [Function.comp_apply]
  rw [map_smul, map_sub]
  have hcomm : U s (U t u) = U t (U s u) := by
    have a := congr_arg (fun E : L2Space ≃ₗᵢ[ℂ] L2Space => E u) (hU.2.1 s t)
    have b := congr_arg (fun E : L2Space ≃ₗᵢ[ℂ] L2Space => E u) (hU.2.1 t s)
    simp only [LinearIsometryEquiv.trans_apply] at a b
    rw [← a, add_comm, b]
  rw [hcomm]

private lemma evolution_H1_bound_of_H2 {U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space} (hU : IsCoulombEvolution U)
    {u : L2Space} (hu : InSobolevH2 u) {pu : Fin 3 → L2Space}
    (hpu : ∀ j, HasMomentum j u (pu j)) (t : ℝ)
    {wt : Fin 3 → L2Space} (hwt : ∀ j, HasMomentum j (U t u) (wt j)) :
    ∑ j : Fin 3, ‖wt j‖ ^ 2 ≤ 2 * ∑ j : Fin 3, ‖pu j‖ ^ 2 + ‖u‖ ^ 2 := by
  let h := freeLap u + coulombPot u
  have H : HasCoulombHamiltonian u h := hasCoulomb_iff.mpr ⟨hu, rfl⟩
  have Ht : HasCoulombHamiltonian (U t u) (U t h) := evolution_preserves_H hU H t
  have h1 := hasCoulomb_mom_sq_le Ht hwt
  rw [(U t).inner_map_map u h] at h1
  have hre : (⟪u, h⟫).re = ∑ j : Fin 3, ‖pu j‖ ^ 2 + (⟪u, coulombPot u⟫).re := by
    simp only [h, inner_add_right, Complex.add_re, inner_freeLap_eq_mom_sq hu hpu,
      Complex.ofReal_re]
  have hpot : (⟪u, coulombPot u⟫).re ≤ ∑ j : Fin 3, ‖pu j‖ ^ 2 + ‖u‖ ^ 2 := by
    have hcs : (⟪u, coulombPot u⟫).re ≤ ‖u‖ * ‖coulombPot u‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hhd := coulombPot_norm_sq_le hpu
    set S := Real.sqrt (∑ j : Fin 3, ‖pu j‖ ^ 2)
    have hS2 : S ^ 2 = ∑ j : Fin 3, ‖pu j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hvn : ‖coulombPot u‖ ≤ 2 * S :=
      le_of_sq_le_sq (by rw [mul_pow, hS2]; linarith) (by positivity)
    calc (⟪u, coulombPot u⟫).re ≤ ‖u‖ * (2 * S) :=
          hcs.trans (mul_le_mul_of_nonneg_left hvn (norm_nonneg u))
      _ ≤ S ^ 2 + ‖u‖ ^ 2 := by nlinarith [sq_nonneg (S - ‖u‖)]
      _ = ∑ j : Fin 3, ‖pu j‖ ^ 2 + ‖u‖ ^ 2 := by rw [hS2]
  linarith

private lemma evolution_preserves_H1 {U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space} (hU : IsCoulombEvolution U)
    {u : L2Space} {pu : Fin 3 → L2Space} (hpu : ∀ j, HasMomentum j u (pu j)) (t : ℝ) :
    ∃ wt : Fin 3 → L2Space,
      (∀ j, HasMomentum j (U t u) (wt j)) ∧
      ∑ j : Fin 3, ‖wt j‖ ^ 2 ≤ 2 * ∑ j : Fin 3, ‖pu j‖ ^ 2 + ‖u‖ ^ 2 := by
  obtain ⟨φ, hφu, hφw⟩ := schwartz_dense_H1 hpu
  let un : ℕ → L2Space := fun n => (φ n).toLp 2 volume
  let wn : ℕ → Fin 3 → L2Space := fun n j => ((-Complex.I) • (∂_{stdBasis j} (φ n))).toLp 2 volume
  have hun_H2 : ∀ n, InSobolevH2 (un n) := fun n => schwartz_inH2 (φ n)
  have hwn_m : ∀ n j, HasMomentum j (un n) (wn n j) := fun n j => hasMomentum_schwartz j (φ n)
  have hwt_ex : ∀ n j, ∃ w : L2Space, HasMomentum j (U t (un n)) w := fun n =>
    inH2_to_inH1 (hasCoulomb_iff.mp
      (evolution_preserves_H hU (hasCoulomb_iff.mpr ⟨hun_H2 n, rfl⟩) t)).1
  choose wtn hwtn using hwt_ex
  have hdiff_H2 : ∀ n m, InSobolevH2 (un n - un m) := fun n m =>
    (hasCoulomb_iff.mp (hasCoulomb_sub (hasCoulomb_iff.mpr ⟨hun_H2 n, rfl⟩)
      (hasCoulomb_iff.mpr ⟨hun_H2 m, rfl⟩))).1
  have hcau : ∀ j : Fin 3, CauchySeq (fun n => wtn n j) := fun j => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcu := Metric.cauchySeq_iff.mp hφu.cauchySeq (ε / 2) (half_pos hε)
    have hcw : ∀ i : Fin 3, ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (wn n i) (wn m i) < ε / 4 :=
      fun i => Metric.cauchySeq_iff.mp (hφw i).cauchySeq (ε / 4) (by positivity)
    obtain ⟨Nu, hNu⟩ := hcu
    choose Nw hNw using hcw
    let N := max Nu (Finset.univ.sup Nw)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hbd : ∑ i : Fin 3, ‖wtn n i - wtn m i‖ ^ 2 ≤
        2 * ∑ i : Fin 3, ‖wn n i - wn m i‖ ^ 2 + ‖un n - un m‖ ^ 2 := by
      have hmU : ∀ i, HasMomentum i (U t (un n - un m)) (wtn n i - wtn m i) := fun i => by
        rw [map_sub]; exact hasMomentum_sub (hwtn n i) (hwtn m i)
      exact evolution_H1_bound_of_H2 hU (hdiff_H2 n m)
        (fun i => hasMomentum_sub (hwn_m n i) (hwn_m m i)) t hmU
    have hji : ‖wtn n j - wtn m j‖ ^ 2 ≤ ∑ i : Fin 3, ‖wtn n i - wtn m i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin 3 => ‖wtn n i - wtn m i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have hdu : ‖un n - un m‖ < ε / 2 := by
      simpa [dist_eq_norm] using hNu n (le_trans (le_max_left _ _) hn) m (le_trans (le_max_left _ _) hm)
    have hdw : ∀ i : Fin 3, ‖wn n i - wn m i‖ < ε / 4 := fun i => by
      have hiN : Nw i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)
      simpa [dist_eq_norm] using hNw i n (le_trans hiN hn) m (le_trans hiN hm)
    have hsw : ∑ i : Fin 3, ‖wn n i - wn m i‖ ^ 2 ≤ 3 * (ε / 4) ^ 2 := by
      calc ∑ i : Fin 3, ‖wn n i - wn m i‖ ^ 2
          ≤ ∑ _i : Fin 3, (ε / 4) ^ 2 := Finset.sum_le_sum fun i _ =>
            sq_le_sq' (by linarith [norm_nonneg (wn n i - wn m i)]) (hdw i).le
        _ = 3 * (ε / 4) ^ 2 := by simp
    have hsq : ‖wtn n j - wtn m j‖ ^ 2 < ε ^ 2 := by
      have : ‖un n - un m‖ ^ 2 < (ε / 2) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (un n - un m)]) hdu
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  choose wt hwt_lim using fun j => cauchySeq_tendsto_of_complete (hcau j)
  have hwt_m : ∀ j, HasMomentum j (U t u) (wt j) := fun j =>
    hasMomentum_closed (fun n => hwtn n j) (((U t).continuous.tendsto u).comp hφu) (hwt_lim j)
  have hlimL : Tendsto (fun n => ∑ j : Fin 3, ‖wtn n j‖ ^ 2) atTop
      (𝓝 (∑ j : Fin 3, ‖wt j‖ ^ 2)) :=
    tendsto_finsetSum _ fun j _ => (((continuous_norm.tendsto _).comp (hwt_lim j)).pow 2)
  have hlimR : Tendsto (fun n => 2 * ∑ j : Fin 3, ‖wn n j‖ ^ 2 + ‖un n‖ ^ 2) atTop
      (𝓝 (2 * ∑ j : Fin 3, ‖pu j‖ ^ 2 + ‖u‖ ^ 2)) :=
    ((tendsto_finsetSum _ fun j _ =>
      (((continuous_norm.tendsto _).comp (hφw j)).pow 2)).const_mul 2).add
      (((continuous_norm.tendsto _).comp hφu).pow 2)
  exact ⟨wt, hwt_m, le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun n =>
    evolution_H1_bound_of_H2 hU (hun_H2 n) (hwn_m n) t (hwtn n))⟩

private lemma integrable_inv_one_add_lap_sq :
    Integrable (fun ξ : Space3 => (1 + lapSym ξ)⁻¹ ^ 2) volume := by
  have hcont : Continuous (fun ξ : Space3 => (1 + lapSym ξ)⁻¹ ^ 2) :=
    (Continuous.inv₀ (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
      fun ξ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (lapSym_nonneg ξ))).pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  have hfin : volume (ball (0 : Space3) 1) < ⊤ := measure_ball_lt_top
  have hfr : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hvol : ∀ r : ℝ, 0 < r →
      volume (ball (0 : Space3) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Space3) 1) := by
    intro r hr
    rw [volume.addHaar_ball_of_pos (0 : Space3) hr, volume.addHaar_ball_of_pos (0 : Space3) one_pos,
      hfr, one_pow, ENNReal.ofReal_one, one_mul]
  let S : ℕ → Set Space3 := fun n => ball (0 : Space3) ((2 : ℝ) ^ (n + 1)) \ ball (0 : Space3) ((2 : ℝ) ^ n)
  have hcov : (univ : Set Space3) = ball (0 : Space3) 1 ∪ ⋃ n : ℕ, S n := by
    ext ξ; simp only [mem_univ, true_iff, mem_union, mem_iUnion, S, Set.mem_sdiff, mem_ball_zero_iff, not_lt]
    by_cases h1 : ‖ξ‖ < 1
    · exact Or.inl h1
    · refine Or.inr ?_; push Not at h1
      have hlog : ∃ n : ℕ, ‖ξ‖ < (2 : ℝ) ^ (n + 1) := by
        obtain ⟨k, hk⟩ := exists_nat_gt ‖ξ‖
        refine ⟨k, lt_of_lt_of_le hk ?_⟩
        have : k < 2 ^ (k + 1) := Nat.lt_pow_self (by norm_num) |> fun h => lt_trans (Nat.lt_succ_self _) h
        exact_mod_cast this.le
      let n := Nat.find hlog
      have hn : ‖ξ‖ < (2 : ℝ) ^ (n + 1) := Nat.find_spec hlog
      refine ⟨n, hn, ?_⟩
      cases hn_eq : n with
      | zero => simpa using h1
      | succ m =>
        have hlt : m < n := hn_eq ▸ Nat.lt_succ_self m
        exact not_lt.mp (Nat.find_min hlog hlt)
  have hball1 : ∫⁻ ξ in ball (0 : Space3) 1, ENNReal.ofReal ((1 + lapSym ξ)⁻¹ ^ 2) ∂volume < ⊤ := by
    calc ∫⁻ ξ in ball (0 : Space3) 1, ENNReal.ofReal ((1 + lapSym ξ)⁻¹ ^ 2) ∂volume
        ≤ ∫⁻ _ξ in ball (0 : Space3) 1, (1 : ℝ≥0∞) ∂volume := lintegral_mono fun ξ => by
          rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
          have : (1 + lapSym ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [lapSym_nonneg ξ])
          exact pow_le_one₀ (inv_nonneg.mpr (by linarith [lapSym_nonneg ξ])) this
      _ = volume (ball (0 : Space3) 1) := by simp
      _ < ⊤ := hfin
  have hshell : ∀ n : ℕ, ∫⁻ ξ in S n, ENNReal.ofReal ((1 + lapSym ξ)⁻¹ ^ 2) ∂volume ≤
      ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ n) * volume (ball (0 : Space3) 1) := fun n => by
    have hbd : ∀ ξ ∈ S n, (1 + lapSym ξ)⁻¹ ^ 2 ≤ ((2 : ℝ) ^ (-4 * (n : ℤ))) := by
      intro ξ ⟨_, hge⟩
      rw [mem_ball_zero_iff, not_lt] at hge
      have hpi2 : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
      have hlap : (2 : ℝ) ^ (2 * n) ≤ 1 + lapSym ξ := by
        have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 ^ n by positivity]) hge
        have : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
        rw [← this]; dsimp only [lapSym]; nlinarith [sq_nonneg ‖ξ‖]
      have h1 : (1 + lapSym ξ)⁻¹ ^ 2 ≤ ((2 : ℝ) ^ (2 * n))⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [lapSym_nonneg ξ]))
          (inv_anti₀ (by positivity) hlap) 2
      refine h1.trans_eq ?_
      rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
    calc ∫⁻ ξ in S n, ENNReal.ofReal ((1 + lapSym ξ)⁻¹ ^ 2) ∂volume
        ≤ ∫⁻ _ξ in S n, ENNReal.ofReal ((2 : ℝ) ^ (-4 * (n : ℤ))) ∂volume :=
          setLIntegral_mono measurable_const fun ξ hξ => ENNReal.ofReal_le_ofReal (hbd ξ hξ)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-4 * (n : ℤ))) * volume (S n) := by simp [mul_comm]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-4 * (n : ℤ))) *
            volume (ball (0 : Space3) ((2 : ℝ) ^ (n + 1))) :=
          mul_le_mul_right (measure_mono sdiff_subset) _
      _ = ENNReal.ofReal (8 * (1 / 2 : ℝ) ^ n) * volume (ball (0 : Space3) 1) := by
          rw [hvol _ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have h1 : ((2 : ℝ) ^ (n + 1)) ^ 3 = 8 * (2 : ℝ) ^ (3 * n) := by
            rw [← pow_mul, show (n + 1) * 3 = 3 * n + 3 by ring, pow_add]; ring
          have h2 : (2 : ℝ) ^ (-4 * (n : ℤ)) * (2 : ℝ) ^ (3 * n) = (1 / 2 : ℝ) ^ n := by
            rw [← zpow_natCast (2 : ℝ) (3 * n), ← zpow_add₀ (by norm_num)]
            have : -4 * (n : ℤ) + ↑(3 * n) = -(n : ℤ) := by push_cast; ring
            rw [this, zpow_neg, zpow_natCast, one_div, inv_pow]
          rw [h1]; linarith [congr_arg (8 * ·) h2]
  rw [← setLIntegral_univ, hcov]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨hball1, ?_⟩)
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hshell) ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hfin
  have hsum : Summable (fun n : ℕ => (8 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private lemma integrableOn_inv_norm_sq_ball :
    IntegrableOn (fun x : Space3 => ‖x‖⁻¹ ^ 2) (ball (0 : Space3) 1) volume := by
  have hasm : AEStronglyMeasurable (fun x : Space3 => ‖x‖⁻¹ ^ 2)
      (volume.restrict (ball (0 : Space3) 1)) :=
    ((continuous_norm.measurable.inv.pow_const 2)).aestronglyMeasurable
  refine ⟨hasm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  have hfin : volume (ball (0 : Space3) 1) < ⊤ := measure_ball_lt_top
  have hfr : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hvol : ∀ r : ℝ, 0 < r →
      volume (ball (0 : Space3) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Space3) 1) := by
    intro r hr
    rw [volume.addHaar_ball_of_pos (0 : Space3) hr, volume.addHaar_ball_of_pos (0 : Space3) one_pos,
      hfr, one_pow, ENNReal.ofReal_one, one_mul]
  let A : ℕ → Set Space3 := fun n =>
    ball (0 : Space3) ((1 / 2 : ℝ) ^ n) \ ball (0 : Space3) ((1 / 2 : ℝ) ^ (n + 1))
  have hcov : ball (0 : Space3) 1 = ({0} : Set Space3) ∪ ⋃ n : ℕ, A n := by
    ext x; simp only [mem_ball_zero_iff, mem_union, mem_singleton_iff, mem_iUnion, A, Set.mem_sdiff, not_lt]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
        have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ ‖x‖ := by
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
          exact ⟨k, le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hk.le⟩
        let n := Nat.find hex
        refine ⟨n, ?_, Nat.find_spec hex⟩
        cases hn_eq : n with
        | zero => simpa using hx
        | succ m =>
          have hlt : m < n := hn_eq ▸ Nat.lt_succ_self m
          exact not_le.mp (Nat.find_min hex hlt)
    · rintro (rfl | ⟨n, hn, _⟩)
      · simp
      · exact lt_of_lt_of_le hn (pow_le_one₀ (by norm_num) (by norm_num))
  have hshell : ∀ n : ℕ, ∫⁻ x in A n, ENNReal.ofReal (‖x‖⁻¹ ^ 2) ∂volume ≤
      ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n) * volume (ball (0 : Space3) 1) := fun n => by
    have hbd : ∀ x ∈ A n, ‖x‖⁻¹ ^ 2 ≤ 4 * (4 : ℝ) ^ n := fun x ⟨_, hge⟩ => by
      rw [mem_ball_zero_iff, not_lt] at hge
      have h1 : ‖x‖⁻¹ ≤ ((1 / 2 : ℝ) ^ (n + 1))⁻¹ := inv_anti₀ (by positivity) hge
      have h2 : ((1 / 2 : ℝ) ^ (n + 1))⁻¹ = 2 * (2 : ℝ) ^ n := by
        rw [one_div, inv_pow, inv_inv, pow_succ]; ring
      rw [h2] at h1
      calc ‖x‖⁻¹ ^ 2 ≤ (2 * (2 : ℝ) ^ n) ^ 2 := sq_le_sq' (by linarith [inv_nonneg.mpr (norm_nonneg x)]) h1
        _ = 4 * (4 : ℝ) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    calc ∫⁻ x in A n, ENNReal.ofReal (‖x‖⁻¹ ^ 2) ∂volume
        ≤ ∫⁻ _x in A n, ENNReal.ofReal (4 * (4 : ℝ) ^ n) ∂volume :=
          setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (hbd x hx)
      _ = ENNReal.ofReal (4 * (4 : ℝ) ^ n) * volume (A n) := by simp
      _ ≤ ENNReal.ofReal (4 * (4 : ℝ) ^ n) * volume (ball (0 : Space3) ((1 / 2 : ℝ) ^ n)) :=
          mul_le_mul_right (measure_mono sdiff_subset) _
      _ = ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n) * volume (ball (0 : Space3) 1) := by
          rw [hvol _ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have : (4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 3 = (1 / 2 : ℝ) ^ n := by
            rw [← pow_mul, show ((1 / 2 : ℝ) ^ (n * 3)) = ((1 / 8 : ℝ) ^ n) by
              rw [mul_comm, pow_mul]; norm_num, ← mul_pow]; norm_num
          linarith
  rw [hcov]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩)
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _)
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum hshell) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hfin
  have hsum : Summable (fun n : ℕ => (4 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private def sobolevConst : ℝ :=
  Real.sqrt (∫ ξ : Space3, (1 + lapSym ξ)⁻¹ ^ 2)

private lemma sobolevConst_nonneg : 0 ≤ sobolevConst := Real.sqrt_nonneg _

private lemma sobolev_ae_bdd {u : L2Space} (hu : InSobolevH2 u) :
    ∀ᵐ x : Space3 ∂volume, ‖(u : Space3 → ℂ) x‖ ≤ sobolevConst * (‖u‖ + ‖freeLap u‖) := by
  have hsch : ∀ (φ : 𝓢(Space3, ℂ)) (x : Space3),
      ‖φ x‖ ≤ sobolevConst * (‖φ.toLp 2 volume‖ + ‖freeLap (φ.toLp 2 volume)‖) := by
    intro φ x
    have hinv : φ x = (FourierTransform.fourierInv (𝓕 φ : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ)) x := by
      rw [FourierTransform.fourierInv_fourier_eq]
    have hle1 : ‖φ x‖ ≤ ∫ ξ : Space3, ‖(𝓕 φ) ξ‖ := by
      rw [hinv]
      have h1 : ‖(𝓕⁻ (𝓕 φ)) x‖ ≤ ‖(𝓕 φ).toLp 1 volume‖ := by
        have hfeq : (𝓕⁻ (𝓕 φ)) x = (𝓕 (𝓕 φ)) (-x) := rfl
        rw [hfeq]; exact SchwartzMap.norm_fourier_apply_le_toLp_one (𝓕 φ) (-x)
      refine h1.trans_eq ?_
      rw [Lp.norm_def, MeasureTheory.eLpNorm_one_eq_lintegral_enorm,
        ← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (memLp_one_iff_integrable.mp (Lp.memLp _)),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      refine integral_congr_ae ?_
      filter_upwards [φ.fourierTransformCLM ℂ |>.coeFn_toLp 1 volume] with ξ hξ
      exact congr_arg norm hξ
    let w1 : Space3 → ℝ := fun ξ => (1 + lapSym ξ)⁻¹
    let w2 : Space3 → ℝ := fun ξ => (1 + lapSym ξ) * ‖(𝓕 φ) ξ‖
    have hw1 : MemLp w1 2 volume := by
      refine (memLp_two_iff_integrable_sq ?_).mpr integrable_inv_one_add_lap_sq
      exact (Continuous.inv₀ (continuous_const.add (continuous_const.mul (continuous_norm.pow 2)))
        fun ξ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (lapSym_nonneg ξ))).aestronglyMeasurable
    have hg_eq : (ftL2 (φ.toLp 2 volume + freeLap (φ.toLp 2 volume)) : Space3 → ℂ) =ᵐ[volume]
        fun ξ => (((1 + lapSym ξ : ℝ) : ℂ)) * (𝓕 φ) ξ := by
      rw [map_add]
      filter_upwards [Lp.coeFn_add (ftL2 (φ.toLp 2 volume)) (ftL2 (freeLap (φ.toLp 2 volume))),
        fourier_freeLap (schwartz_inH2 φ),
        (ftL2_toLp φ) ▸ schwartz_toLp_ae (𝓕 φ)] with ξ ha hfl hf
      simp only [Pi.add_apply] at ha; rw [ha, hfl, hf]; push_cast; ring
    have hw2_ae : w2 =ᵐ[volume]
        fun ξ => ‖(ftL2 (φ.toLp 2 volume + freeLap (φ.toLp 2 volume)) : Space3 → ℂ) ξ‖ := by
      filter_upwards [hg_eq] with ξ hξ
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [lapSym_nonneg ξ])]
    have hw2 : MemLp w2 2 volume :=
      (Lp.memLp (ftL2 (φ.toLp 2 volume + freeLap (φ.toLp 2 volume)))).norm.ae_eq hw2_ae.symm
    have hcs : ∫ ξ : Space3, w1 ξ * w2 ξ ≤ ‖hw1.toLp w1‖ * ‖hw2.toLp w2‖ := by
      have hreal_in : @inner ℝ _ _ (hw1.toLp w1) (hw2.toLp w2) = ∫ ξ, w1 ξ * w2 ξ := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw1.coeFn_toLp, hw2.coeFn_toLp] with ξ e1 e2
        simp [e1, e2, mul_comm]
      rw [← hreal_in]; exact real_inner_le_norm _ _
    have hprod_eq : ∀ ξ, ‖(𝓕 φ) ξ‖ = w1 ξ * w2 ξ := fun ξ => by
      dsimp only [w1, w2]; rw [inv_mul_cancel_left₀ (by linarith [lapSym_nonneg ξ])]
    have hn1 : ‖hw1.toLp w1‖ = sobolevConst := by
      have hsq : ‖hw1.toLp w1‖ ^ 2 = ∫ ξ, w1 ξ ^ 2 := by
        rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw1.coeFn_toLp] with ξ e1; simp [e1, sq]
      rw [sobolevConst, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hn2 : ‖hw2.toLp w2‖ ≤ ‖φ.toLp 2 volume‖ + ‖freeLap (φ.toLp 2 volume)‖ := by
      have heq : ‖hw2.toLp w2‖ = ‖ftL2 (φ.toLp 2 volume + freeLap (φ.toLp 2 volume))‖ := by
        have h1 : ‖hw2.toLp w2‖ = (eLpNorm w2 2 volume).toReal := by
          rw [Lp.norm_def, eLpNorm_congr_ae hw2.coeFn_toLp]
        rw [h1, eLpNorm_congr_ae hw2_ae, eLpNorm_norm, ← Lp.norm_def]
      rw [heq, ftL2.norm_map]; exact norm_add_le _ _
    calc ‖φ x‖ ≤ ∫ ξ, ‖(𝓕 φ) ξ‖ := hle1
      _ = ∫ ξ, w1 ξ * w2 ξ := by simp_rw [hprod_eq]
      _ ≤ ‖hw1.toLp w1‖ * ‖hw2.toLp w2‖ := hcs
      _ ≤ sobolevConst * (‖φ.toLp 2 volume‖ + ‖freeLap (φ.toLp 2 volume)‖) := by
          rw [hn1]; exact mul_le_mul_of_nonneg_left hn2 sobolevConst_nonneg
  obtain ⟨φ, hφu, hφl⟩ := schwartz_dense_H2 hu
  obtain ⟨sub, hsub_mono, hsub_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hφu).exists_seq_tendsto_ae
  have hlimR : Tendsto (fun k => sobolevConst *
      (‖(φ (sub k)).toLp 2 volume‖ + ‖freeLap ((φ (sub k)).toLp 2 volume)‖)) atTop
      (𝓝 (sobolevConst * (‖u‖ + ‖freeLap u‖))) :=
    tendsto_const_nhds.mul
      ((((continuous_norm.tendsto _).comp (hφu.comp hsub_mono.tendsto_atTop))).add
        (((continuous_norm.tendsto _).comp (hφl.comp hsub_mono.tendsto_atTop))))
  filter_upwards [hsub_ae, ae_all_iff.mpr fun k => schwartz_toLp_ae (φ (sub k))] with x ht heq
  have htx : Tendsto (fun k => ‖φ (sub k) x‖) atTop (𝓝 ‖(u : Space3 → ℂ) x‖) :=
    (ht.congr fun k => heq k).norm
  exact le_of_tendsto_of_tendsto htx hlimR (Eventually.of_forall fun k => hsch (φ (sub k)) x)

private lemma freeLap_le_coulomb {u h : L2Space} (H : HasCoulombHamiltonian u h) :
    ‖freeLap u‖ ≤ 2 * ‖h‖ + 8 * ‖u‖ := by
  obtain ⟨hu, hfl⟩ := hasCoulomb_iff.mp H
  choose w hw using inH2_to_inH1 hu
  have hmsq : ∑ j : Fin 3, ‖w j‖ ^ 2 ≤ ‖u‖ * ‖freeLap u‖ := by
    have hid := inner_freeLap_eq_mom_sq hu hw
    have : (∑ j : Fin 3, ‖w j‖ ^ 2 : ℝ) = ‖(⟪u, freeLap u⟫ : ℂ)‖ := by
      rw [hid, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [this]; exact norm_inner_le_norm _ _
  have hvsq : ‖coulombPot u‖ ^ 2 ≤ ((1 / 2) * ‖freeLap u‖ + 4 * ‖u‖) ^ 2 := by
    have := coulombPot_norm_sq_le hw
    nlinarith [sq_nonneg ((1 / 2) * ‖freeLap u‖ - 4 * ‖u‖), norm_nonneg u, norm_nonneg (freeLap u)]
  have hv : ‖coulombPot u‖ ≤ (1 / 2) * ‖freeLap u‖ + 4 * ‖u‖ :=
    le_of_sq_le_sq hvsq (by positivity)
  have hsub : freeLap u = h - coulombPot u := eq_sub_of_add_eq hfl.symm
  have hle : ‖freeLap u‖ ≤ ‖h‖ + ‖coulombPot u‖ := hsub ▸ norm_sub_le h (coulombPot u)
  linarith

private def forceConst : ℝ :=
  2 * sobolevConst * Real.sqrt (∫ x in ball (0 : Space3) 1, ‖x‖⁻¹ ^ 2)

private lemma force_pair_integrable_and_bound (j : Fin 3)
    {ψ₁ ψ₂ : L2Space} (h₁ : InSobolevH2 ψ₁) {w₂ : Fin 3 → L2Space}
    (hw₂ : ∀ i, HasMomentum i ψ₂ (w₂ i)) :
    Integrable (fun x : Space3 =>
      starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
        (ψ₂ : Space3 → ℂ) x) volume ∧
    ‖∫ x : Space3, starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
        (ψ₂ : Space3 → ℂ) x‖ ≤
      forceConst * (‖ψ₁‖ + ‖freeLap ψ₁‖) * Real.sqrt (∑ i : Fin 3, ‖w₂ i‖ ^ 2) +
        ‖ψ₁‖ * ‖ψ₂‖ := by
  let F : Space3 → ℂ := fun x =>
    starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (ψ₂ : Space3 → ℂ) x
  have hFm : AEStronglyMeasurable F volume :=
    ((((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable
      (Lp.memLp ψ₁).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.measurable.comp
        ((PiLp.continuous_apply 2 _ j).measurable.div
          (continuous_norm.measurable.pow_const 3))).aestronglyMeasurable)).mul
      (Lp.memLp ψ₂).aestronglyMeasurable
  let M : ℝ := sobolevConst * (‖ψ₁‖ + ‖freeLap ψ₁‖)
  have hM0 : 0 ≤ M := mul_nonneg sobolevConst_nonneg (by positivity)
  have hbdd := sobolev_ae_bdd h₁
  have hne0 : ∀ᵐ x : Space3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hker : ∀ x : Space3, x ≠ 0 → |x j / ‖x‖ ^ 3| ≤ ‖x‖⁻¹ ^ 2 := fun x hx => by
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    rw [abs_div, abs_of_pos (pow_pos hnx 3), inv_pow, ← one_div]
    rw [div_le_div_iff₀ (pow_pos hnx 3) (sq_pos_of_pos hnx)]
    calc |x j| * ‖x‖ ^ 2 ≤ ‖x‖ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hxj (sq_nonneg _)
      _ = 1 * ‖x‖ ^ 3 := by ring
  let h2 := coulombPot ψ₂
  have hh2_ae := coulombPot_ae (fun i => ⟨w₂ i, hw₂ i⟩)
  have hh2_le : ‖h2‖ ≤ 2 * Real.sqrt (∑ i : Fin 3, ‖w₂ i‖ ^ 2) :=
    le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using coulombPot_norm_sq_le hw₂) (by positivity)
  have hinv_m : MemLp (fun x : Space3 => ‖x‖⁻¹) 2 (volume.restrict (ball (0 : Space3) 1)) :=
    (memLp_two_iff_integrable_sq continuous_norm.measurable.inv.aestronglyMeasurable).mpr
      integrableOn_inv_norm_sq_ball
  have hgB_i : IntegrableOn (fun x : Space3 => M * (‖x‖⁻¹ * ‖(h2 : Space3 → ℂ) x‖))
      (ball (0 : Space3) 1) volume :=
    (hinv_m.integrable_mul (((Lp.memLp h2).restrict (ball (0 : Space3) 1)).norm)).const_mul M
  have hpwB : ∀ᵐ x ∂(volume.restrict (ball (0 : Space3) 1)),
      ‖F x‖ ≤ M * (‖x‖⁻¹ * ‖(h2 : Space3 → ℂ) x‖) := by
    filter_upwards [ae_restrict_of_ae hbdd, ae_restrict_of_ae hne0, ae_restrict_of_ae hh2_ae]
      with x hb hx he
    simp only [F, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    calc ‖(ψ₁ : Space3 → ℂ) x‖ * |x j / ‖x‖ ^ 3| * ‖(ψ₂ : Space3 → ℂ) x‖
        ≤ M * ‖x‖⁻¹ ^ 2 * ‖(ψ₂ : Space3 → ℂ) x‖ := by
          gcongr; exact hker x hx
      _ = M * (‖x‖⁻¹ * (‖x‖⁻¹ * ‖(ψ₂ : Space3 → ℂ) x‖)) := by ring
  have hFB : IntegrableOn F (ball (0 : Space3) 1) volume := hgB_i.mono' hFm.restrict hpwB
  have hgC_i : Integrable (fun x : Space3 => ‖(ψ₁ : Space3 → ℂ) x‖ * ‖(ψ₂ : Space3 → ℂ) x‖) volume :=
    (Lp.memLp ψ₁).norm.integrable_mul (Lp.memLp ψ₂).norm
  have hpwC : ∀ᵐ x ∂(volume.restrict (ball (0 : Space3) 1)ᶜ),
      ‖F x‖ ≤ ‖(ψ₁ : Space3 → ℂ) x‖ * ‖(ψ₂ : Space3 → ℂ) x‖ := by
    rw [ae_restrict_iff' measurableSet_ball.compl]
    exact Eventually.of_forall fun x hx => by
      have hge1 : 1 ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx)
      have hx0 : x ≠ 0 := fun h => by subst h; norm_num at hge1
      have hk1 : |x j / ‖x‖ ^ 3| ≤ 1 :=
        (hker x hx0).trans (pow_le_one₀ (inv_nonneg.mpr (norm_nonneg x)) (inv_le_one_of_one_le₀ hge1))
      simp only [F, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      calc ‖(ψ₁ : Space3 → ℂ) x‖ * |x j / ‖x‖ ^ 3| * ‖(ψ₂ : Space3 → ℂ) x‖
          ≤ ‖(ψ₁ : Space3 → ℂ) x‖ * 1 * ‖(ψ₂ : Space3 → ℂ) x‖ := by gcongr
        _ = ‖(ψ₁ : Space3 → ℂ) x‖ * ‖(ψ₂ : Space3 → ℂ) x‖ := by ring
  have hFC : IntegrableOn F (ball (0 : Space3) 1)ᶜ volume :=
    hgC_i.integrableOn.mono' hFm.restrict hpwC
  have hFi : Integrable F volume := by
    rw [← integrableOn_univ, ← union_compl_self (ball (0 : Space3) 1)]
    exact hFB.union hFC
  refine ⟨hFi, ?_⟩
  have hsplit : ∫ x, F x = (∫ x in ball (0 : Space3) 1, F x) +
      (∫ x in (ball (0 : Space3) 1)ᶜ, F x) :=
    (integral_add_compl measurableSet_ball hFi).symm
  have hB_le : ‖∫ x in ball (0 : Space3) 1, F x‖ ≤
      forceConst * (‖ψ₁‖ + ‖freeLap ψ₁‖) * Real.sqrt (∑ i : Fin 3, ‖w₂ i‖ ^ 2) := by
    have h1 := (norm_integral_le_integral_norm _).trans (integral_mono_ae hFB.norm hgB_i hpwB)
    rw [integral_const_mul] at h1
    let l1 := hinv_m.toLp (fun x : Space3 => ‖x‖⁻¹)
    let l2 := (((Lp.memLp h2).restrict (ball (0 : Space3) 1)).norm).toLp (fun x : Space3 => ‖(h2 : Space3 → ℂ) x‖)
    have hcs : ∫ x in ball (0 : Space3) 1, ‖x‖⁻¹ * ‖(h2 : Space3 → ℂ) x‖ ≤ ‖l1‖ * ‖l2‖ := by
      have hin : @inner ℝ _ _ l1 l2 = ∫ x in ball (0 : Space3) 1, ‖x‖⁻¹ * ‖(h2 : Space3 → ℂ) x‖ := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hinv_m.coeFn_toLp, (((Lp.memLp h2).restrict (ball (0 : Space3) 1)).norm).coeFn_toLp] with x e1 e2
        change l2 x * l1 x = ‖x‖⁻¹ * ‖(h2 : Space3 → ℂ) x‖
        rw [e1, e2, mul_comm]
      rw [← hin]; exact real_inner_le_norm l1 l2
    have hl1 : ‖l1‖ = Real.sqrt (∫ x in ball (0 : Space3) 1, ‖x‖⁻¹ ^ 2) := by
      have hsq : ‖l1‖ ^ 2 = ∫ x in ball (0 : Space3) 1, ‖x‖⁻¹ ^ 2 := by
        rw [@norm_sq_eq_re_inner ℝ, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hinv_m.coeFn_toLp] with x e; change l1 x * l1 x = ‖x‖⁻¹ ^ 2; rw [e, sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hl2 : ‖l2‖ ≤ ‖h2‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top l2) (Lp.eLpNorm_ne_top h2)).mpr ?_
      rw [eLpNorm_congr_ae (((Lp.memLp h2).restrict (ball (0 : Space3) 1)).norm).coeFn_toLp, eLpNorm_norm]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    calc ‖∫ x in ball (0 : Space3) 1, F x‖
        ≤ M * (‖l1‖ * ‖l2‖) := h1.trans (mul_le_mul_of_nonneg_left hcs hM0)
      _ ≤ M * (Real.sqrt (∫ x in ball (0 : Space3) 1, ‖x‖⁻¹ ^ 2) *
            (2 * Real.sqrt (∑ i : Fin 3, ‖w₂ i‖ ^ 2))) := by
          rw [hl1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hl2.trans hh2_le) (Real.sqrt_nonneg _)) hM0
      _ = forceConst * (‖ψ₁‖ + ‖freeLap ψ₁‖) * Real.sqrt (∑ i : Fin 3, ‖w₂ i‖ ^ 2) := by
          dsimp only [M, forceConst]; ring
  have hC_le : ‖∫ x in (ball (0 : Space3) 1)ᶜ, F x‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := by
    have h1 := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hFC.norm hgC_i.integrableOn hpwC)
    have h2 : ∫ x in (ball (0 : Space3) 1)ᶜ, ‖(ψ₁ : Space3 → ℂ) x‖ * ‖(ψ₂ : Space3 → ℂ) x‖ ≤
        ∫ x, ‖(ψ₁ : Space3 → ℂ) x‖ * ‖(ψ₂ : Space3 → ℂ) x‖ :=
      setIntegral_le_integral hgC_i (Eventually.of_forall fun _ => by positivity)
    have h3 : ∫ x, ‖(ψ₁ : Space3 → ℂ) x‖ * ‖(ψ₂ : Space3 → ℂ) x‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := by
      have hm1 : MemLp (fun x => ‖(ψ₁ : Space3 → ℂ) x‖) (ENNReal.ofReal 2) volume := by
        simpa using (Lp.memLp ψ₁).norm
      have hm2 : MemLp (fun x => ‖(ψ₂ : Space3 → ℂ) x‖) (ENNReal.ofReal 2) volume := by
        simpa using (Lp.memLp ψ₂).norm
      have hhq := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hm1 hm2
      simp only [Real.norm_eq_abs, abs_norm] at hhq
      have hn1 : (∫ a, ‖(ψ₁ : Space3 → ℂ) a‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖ψ₁‖ := by
        simp_rw [Real.rpow_two, ← l2_norm_sq_integral, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      have hn2 : (∫ a, ‖(ψ₂ : Space3 → ℂ) a‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖ψ₂‖ := by
        simp_rw [Real.rpow_two, ← l2_norm_sq_integral, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      rwa [hn1, hn2] at hhq
    exact (h1.trans h2).trans h3
  exact (hsplit ▸ norm_add_le _ _).trans (add_le_add hB_le hC_le)

private lemma freeLap_sub {u₁ u₂ : L2Space} (h₁ : InSobolevH2 u₁) (h₂ : InSobolevH2 u₂) :
    freeLap (u₁ - u₂) = freeLap u₁ - freeLap u₂ := by
  have hd : InSobolevH2 (u₁ - u₂) :=
    (hasCoulomb_iff.mp (hasCoulomb_sub (hasCoulomb_iff.mpr ⟨h₁, rfl⟩) (hasCoulomb_iff.mpr ⟨h₂, rfl⟩))).1
  apply ftL2.injective; rw [map_sub]; refine Lp.ext_iff.mpr ?_
  have hfd : (ftL2 (u₁ - u₂) : Space3 → ℂ) =ᵐ[volume] ((ftL2 u₁ : Space3 → ℂ) - (ftL2 u₂ : Space3 → ℂ)) := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [fourier_freeLap hd, fourier_freeLap h₁, fourier_freeLap h₂,
    Lp.coeFn_sub (ftL2 (freeLap u₁)) (ftL2 (freeLap u₂)), hfd] with ξ e0 e1 e2 es ed
  change (ftL2 (freeLap (u₁ - u₂)) : Space3 → ℂ) ξ =
    ((ftL2 (freeLap u₁) - ftL2 (freeLap u₂) : L2Space) : Space3 → ℂ) ξ
  rw [e0, es, Pi.sub_apply, e1, e2, ed, Pi.sub_apply, mul_sub]

private lemma mom_sq_le_norm_mul_freeLap {u : L2Space} (hu : InSobolevH2 u)
    {w : Fin 3 → L2Space} (hw : ∀ k, HasMomentum k u (w k)) (i : Fin 3) :
    ‖w i‖ ^ 2 ≤ ‖u‖ * ‖freeLap u‖ := by
  have hid := inner_freeLap_eq_mom_sq hu hw
  have hsum : ∑ k : Fin 3, ‖w k‖ ^ 2 ≤ ‖u‖ * ‖freeLap u‖ := by
    have h1 : (∑ k : Fin 3, ‖w k‖ ^ 2 : ℝ) = ‖(⟪u, freeLap u⟫ : ℂ)‖ := by
      rw [hid, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [h1]; exact norm_inner_le_norm u (freeLap u)
  exact (Finset.single_le_sum (f := fun k : Fin 3 => ‖w k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hsum

set_option maxHeartbeats 800000 in
private lemma coulomb_commutator (j : Fin 3) {ψ₁ ψ₂ h₁ h₂ : L2Space}
    {w₁ w₂ : Fin 3 → L2Space}
    (H1 : HasCoulombHamiltonian ψ₁ h₁) (H2 : HasCoulombHamiltonian ψ₂ h₂)
    (hw₁ : ∀ i, HasMomentum i ψ₁ (w₁ i)) (hw₂ : ∀ i, HasMomentum i ψ₂ (w₂ i)) :
    Complex.I * ⟪h₁, w₂ j⟫ - Complex.I * ⟪w₁ j, h₂⟫ =
      ∫ x : Space3, starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
        (ψ₂ : Space3 → ℂ) x := by
  obtain ⟨hu₁, rfl⟩ := hasCoulomb_iff.mp H1
  obtain ⟨hu₂, rfl⟩ := hasCoulomb_iff.mp H2
  have hlhs_red : Complex.I * ⟪freeLap ψ₁ + coulombPot ψ₁, w₂ j⟫ -
      Complex.I * ⟪w₁ j, freeLap ψ₂ + coulombPot ψ₂⟫ =
      Complex.I * ⟪coulombPot ψ₁, w₂ j⟫ - Complex.I * ⟪w₁ j, coulombPot ψ₂⟫ := by
    rw [inner_add_left, inner_add_right, inner_freeLap_mom_comm hu₁ hu₂ (hw₁ j) (hw₂ j)]; ring
  rw [hlhs_red]
  have hsch : ∀ (φ₁ φ₂ : 𝓢(Space3, ℂ)),
      Complex.I * ⟪coulombPot (φ₁.toLp 2 volume),
          ((-Complex.I) • (∂_{stdBasis j} φ₂)).toLp 2 volume⟫ -
        Complex.I * ⟪((-Complex.I) • (∂_{stdBasis j} φ₁)).toLp 2 volume,
          coulombPot (φ₂.toLp 2 volume)⟫ =
      ∫ x : Space3, starRingEnd ℂ (φ₁ x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * φ₂ x := by
    intro φ₁ φ₂
    have hreg : ∀ n : ℕ,
        ∫ x : Space3, (((‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (starRingEnd ℂ (φ₁ x) * (∂_{stdBasis j} φ₂) x +
            starRingEnd ℂ ((∂_{stdBasis j} φ₁) x) * φ₂ x) =
        ∫ x : Space3, starRingEnd ℂ (φ₁ x) *
          ((x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * φ₂ x := by
      intro n
      let ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      let vε : Space3 → ℝ := fun x => (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))
      let F : Space3 → ℂ := fun x => (vε x : ℂ) * (starRingEnd ℂ (φ₁ x) * φ₂ x)
      have hv_pos : ∀ x : Space3, 0 < ‖x‖ ^ 2 + ε ^ 2 := fun x => by positivity
      have hv_le : ∀ x, vε x ≤ ε⁻¹ := fun x => by
        dsimp only [vε]
        calc (‖x‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))
            ≤ (ε ^ 2) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by linarith [sq_nonneg ‖x‖]) (by norm_num)
          _ = ε⁻¹ := by
              rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; norm_num; rw [Real.rpow_neg_one]
      have hcdF : ContDiff ℝ 1 F := by
        have hcv : ContDiff ℝ 1 vε :=
          ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun x => (hv_pos x).ne'
        exact (Complex.ofRealCLM.contDiff.comp hcv).mul
          (((RCLike.conjCLE (K := ℂ)).toContinuousLinearEquiv.contDiff.comp (φ₁.smooth 1)).mul
            (φ₂.smooth 1))
      have hderF : ∀ x : Space3, fderiv ℝ F x (stdBasis j) =
          (vε x : ℂ) * (starRingEnd ℂ (φ₁ x) * (∂_{stdBasis j} φ₂) x +
            starRingEnd ℂ ((∂_{stdBasis j} φ₁) x) * φ₂ x) -
          starRingEnd ℂ (φ₁ x) *
            ((x j * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * φ₂ x := by
        intro x
        have hg : HasDerivAt (fun t : ℝ => x + t • stdBasis j) (stdBasis j) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (stdBasis j) |>.const_add x
        have hcomp : HasDerivAt (fun t : ℝ => F (x + t • stdBasis j))
            (fderiv ℝ F x (stdBasis j)) 0 := by
          have hf0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • stdBasis j) := by
            simpa using (hcdF.differentiable one_ne_zero x).hasFDerivAt
          exact hf0.comp_hasDerivAt 0 hg
        have hdd : HasDerivAt (fun t : ℝ => ‖x + t • stdBasis j‖ ^ 2 + ε ^ 2) (2 * x j) 0 := by
          have heq : (fun t : ℝ => ‖x + t • stdBasis j‖ ^ 2 + ε ^ 2) =
              fun t => ‖x‖ ^ 2 + 2 * x j * t + t ^ 2 + ε ^ 2 := by
            ext t; simp only [norm_sq_space3]
            have hsb : ∀ k : Fin 3, (x + t • stdBasis j) k = x k + t * (if k = j then 1 else 0) :=
              fun k => by simp [stdBasis, PiLp.single_apply, eq_comm]
            simp only [hsb, Fin.sum_univ_three]
            fin_cases j <;> simp <;> ring
          rw [heq]
          have hd0 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * x j * t + t ^ 2 + ε ^ 2)
              (0 + 2 * x j * 1 + ↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1 + 0) 0 :=
            (((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
              ((hasDerivAt_id (0 : ℝ)).const_mul (2 * x j))).add
              ((hasDerivAt_id (0 : ℝ)).pow 2)).add (hasDerivAt_const (0 : ℝ) (ε ^ 2))
          exact hd0.congr_deriv (by norm_num)
        have hdv : HasDerivAt (fun t : ℝ => (vε (x + t • stdBasis j) : ℂ))
            ((-(x j * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) : ℝ) : ℂ) 0 := by
          have hr : HasDerivAt (fun t : ℝ => vε (x + t • stdBasis j))
              (-(x j * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)))) 0 := by
            refine (hdd.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by simpa using (hv_pos x).ne'))).congr_deriv ?_
            simp only [zero_smul, add_zero]
            rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]; ring
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr).congr_deriv (by simp)
        have hd1 : HasDerivAt (fun t : ℝ => starRingEnd ℂ (φ₁ (x + t • stdBasis j)))
            (starRingEnd ℂ ((∂_{stdBasis j} φ₁) x)) 0 := by
          have h0 : HasDerivAt (fun t : ℝ => φ₁ (x + t • stdBasis j)) ((∂_{stdBasis j} φ₁) x) 0 := by
            have hf0 : HasFDerivAt φ₁ (fderiv ℝ φ₁ x) (x + (0 : ℝ) • stdBasis j) := by
              simpa using (φ₁.smooth 1 |>.differentiable one_ne_zero x).hasFDerivAt
            exact hf0.comp_hasDerivAt 0 hg
          exact (RCLike.conjCLE (K := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h0
        have hd2 : HasDerivAt (fun t : ℝ => φ₂ (x + t • stdBasis j)) ((∂_{stdBasis j} φ₂) x) 0 := by
          have hf0 : HasFDerivAt φ₂ (fderiv ℝ φ₂ x) (x + (0 : ℝ) • stdBasis j) := by
            simpa using (φ₂.smooth 1 |>.differentiable one_ne_zero x).hasFDerivAt
          exact hf0.comp_hasDerivAt 0 hg
        have hdp := hdv.mul (hd1.mul hd2)
        refine hcomp.unique (hdp.congr_deriv ?_)
        simp only [Pi.mul_apply, zero_smul, add_zero, Complex.ofReal_neg]; ring
      have h12 : Integrable (fun x : Space3 => ‖φ₁ x‖ * ‖φ₂ x‖) volume :=
        (φ₁.memLp 2 volume).norm.integrable_mul (φ₂.memLp 2 volume).norm
      have hiF : Integrable F volume :=
        (h12.const_mul ε⁻¹).mono' hcdF.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            dsimp only [F]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg (hv_pos x).le _), RCLike.norm_conj]
            exact mul_le_mul_of_nonneg_right (hv_le x) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hiA : Integrable (fun x : Space3 => (vε x : ℂ) *
          (starRingEnd ℂ (φ₁ x) * (∂_{stdBasis j} φ₂) x +
            starRingEnd ℂ ((∂_{stdBasis j} φ₁) x) * φ₂ x)) volume := by
        have hdom := (((φ₁.memLp 2 volume).norm.integrable_mul
            ((∂_{stdBasis j} φ₂).memLp 2 volume).norm).add
          (((∂_{stdBasis j} φ₁).memLp 2 volume).norm.integrable_mul
            (φ₂.memLp 2 volume).norm)).const_mul ε⁻¹
        refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact (Complex.continuous_ofReal.comp
            (((continuous_norm.pow 2).add continuous_const).rpow_const fun y =>
              Or.inl (hv_pos y).ne')).mul
            (((continuous_star.comp φ₁.continuous).mul (∂_{stdBasis j} φ₂).continuous).add
              ((continuous_star.comp (∂_{stdBasis j} φ₁).continuous).mul φ₂.continuous))
            |>.aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (hv_pos x).le _)]
          refine mul_le_mul (hv_le x) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (inv_nonneg.mpr hε.le)
          simp only [norm_mul, RCLike.norm_conj]; exact le_rfl
      have hkerε : ∀ x : Space3, |x j * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))| ≤ ε⁻¹ ^ 2 := fun x => by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hv_pos x).le _)]
        have hxj : |x j| ≤ (‖x‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
          exact this.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε]))
        calc |x j| * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))
            ≤ (‖x‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hxj (Real.rpow_nonneg (hv_pos x).le _)
          _ = (‖x‖ ^ 2 + ε ^ 2) ^ (-1 : ℝ) := by
              rw [← Real.rpow_add (hv_pos x)]; norm_num
          _ = (‖x‖ ^ 2 + ε ^ 2)⁻¹ := Real.rpow_neg_one _
          _ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hε) (by linarith [sq_nonneg ‖x‖])
          _ = ε⁻¹ ^ 2 := (inv_pow ε 2).symm
      have hiB : Integrable (fun x : Space3 => starRingEnd ℂ (φ₁ x) *
          ((x j * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * φ₂ x) volume := by
        refine (h12.const_mul (ε⁻¹ ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact (((continuous_star.comp φ₁.continuous).mul
            (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).mul
              (((continuous_norm.pow 2).add continuous_const).rpow_const fun y =>
                Or.inl (hv_pos y).ne')))).mul φ₂.continuous).aestronglyMeasurable
        · rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
          calc ‖φ₁ x‖ * |x j * (‖x‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))| * ‖φ₂ x‖
              ≤ ‖φ₁ x‖ * (ε⁻¹ ^ 2) * ‖φ₂ x‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hkerε x) (norm_nonneg _)) (norm_nonneg _)
            _ = ε⁻¹ ^ 2 * (‖φ₁ x‖ * ‖φ₂ x‖) := by ring
      have hdiF : Integrable (fun x : Space3 => fderiv ℝ F x (stdBasis j)) volume :=
        (hiA.sub hiB).congr (Eventually.of_forall fun x => (hderF x).symm)
      have hz := integral_deriv_vanish j hcdF hiF hdiF
      simp_rw [hderF] at hz
      rw [integral_sub hiA hiB] at hz
      exact sub_eq_zero.mp hz
    have hne0 : ∀ᵐ x : Space3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    have hlimL : Tendsto (fun n : ℕ =>
        ∫ x : Space3, (((‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (starRingEnd ℂ (φ₁ x) * (∂_{stdBasis j} φ₂) x +
            starRingEnd ℂ ((∂_{stdBasis j} φ₁) x) * φ₂ x)) atTop
        (𝓝 (∫ x : Space3, ((‖x‖⁻¹ : ℝ) : ℂ) *
          (starRingEnd ℂ (φ₁ x) * (∂_{stdBasis j} φ₂) x +
            starRingEnd ℂ ((∂_{stdBasis j} φ₁) x) * φ₂ x))) := by
      have hv1 := (hardy_H1 (fun i => hasMomentum_schwartz i φ₁)).1
      have hv2 := (hardy_H1 (fun i => hasMomentum_schwartz i φ₂)).1
      let bound : Space3 → ℝ := fun x =>
        ‖((‖x‖⁻¹ : ℝ) : ℂ) * ((φ₁.toLp 2 volume : Space3 → ℂ) x)‖ * ‖(∂_{stdBasis j} φ₂) x‖ +
        ‖(∂_{stdBasis j} φ₁) x‖ * ‖((‖x‖⁻¹ : ℝ) : ℂ) * ((φ₂.toLp 2 volume : Space3 → ℂ) x)‖
      have hbi : Integrable bound volume :=
        (hv1.norm.integrable_mul ((∂_{stdBasis j} φ₂).memLp 2 volume).norm).add
          (((∂_{stdBasis j} φ₁).memLp 2 volume).norm.integrable_mul hv2.norm)
      refine tendsto_integral_of_dominated_convergence bound
        (fun n : ℕ => by
          have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          exact ((Complex.continuous_ofReal.comp
            (((continuous_norm.pow 2).add continuous_const).rpow_const fun y =>
              Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖y‖) (sq_pos_of_pos hp))))).mul
            (((continuous_star.comp φ₁.continuous).mul (∂_{stdBasis j} φ₂).continuous).add
              ((continuous_star.comp (∂_{stdBasis j} φ₁).continuous).mul φ₂.continuous))).aestronglyMeasurable)
        hbi
        (fun n : ℕ => by
          filter_upwards [hne0, schwartz_toLp_ae φ₁, schwartz_toLp_ae φ₂] with x hx e1 e2
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hvle : (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ‖x‖⁻¹ := by
            calc (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(1 / 2 : ℝ))
                ≤ (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnx) (by linarith [sq_nonneg (((n : ℝ) + 1)⁻¹ : ℝ)]) (by norm_num)
              _ = ‖x‖⁻¹ := by
                  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]; norm_num; rw [Real.rpow_neg_one]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          dsimp only [bound]
          rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
          calc (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(1 / 2 : ℝ)) *
                ‖starRingEnd ℂ (φ₁ x) * (∂_{stdBasis j} φ₂) x +
                  starRingEnd ℂ ((∂_{stdBasis j} φ₁) x) * φ₂ x‖
              ≤ ‖x‖⁻¹ * (‖φ₁ x‖ * ‖(∂_{stdBasis j} φ₂) x‖ + ‖(∂_{stdBasis j} φ₁) x‖ * ‖φ₂ x‖) := by
                refine mul_le_mul hvle ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
                simp only [norm_mul, RCLike.norm_conj, le_rfl]
            _ = ‖x‖⁻¹ * ‖φ₁ x‖ * ‖(∂_{stdBasis j} φ₂) x‖ +
                  ‖(∂_{stdBasis j} φ₁) x‖ * (‖x‖⁻¹ * ‖φ₂ x‖) := by ring)
        (by
          filter_upwards [hne0] with x hx
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have h0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) ^ 2) atTop (𝓝 0) := by
            simpa using ((tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2)
          have hr : Tendsto (fun n : ℕ => (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(1 / 2 : ℝ)))
              atTop (𝓝 (‖x‖⁻¹)) := by
            have h1 := ((tendsto_const_nhds.add h0).rpow_const (p := -(1 / 2 : ℝ))
              (Or.inl (by rw [add_zero]; exact (sq_pos_of_pos hnx).ne')))
            have h2 : (‖x‖ ^ 2 + 0) ^ (-(1 / 2 : ℝ)) = ‖x‖⁻¹ := by
              rw [add_zero, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]; norm_num
              rw [Real.rpow_neg_one]
            rwa [h2] at h1
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul tendsto_const_nhds)
    have hlimR : Tendsto (fun n : ℕ =>
        ∫ x : Space3, starRingEnd ℂ (φ₁ x) *
          ((x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * φ₂ x) atTop
        (𝓝 (∫ x : Space3, starRingEnd ℂ (φ₁ x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * φ₂ x)) := by
      let M1 := ‖φ₁.toBoundedContinuousFunction‖
      let M2 := ‖φ₂.toBoundedContinuousFunction‖
      let bound : Space3 → ℝ := fun x =>
        (ball (0 : Space3) 1).indicator (fun y => M1 * M2 * ‖y‖⁻¹ ^ 2) x +
          ‖φ₁ x‖ * ‖φ₂ x‖
      have hbi : Integrable bound volume :=
        (IntegrableOn.integrable_indicator (integrableOn_inv_norm_sq_ball.const_mul (M1 * M2))
          measurableSet_ball).add
          ((φ₁.memLp 2 volume).norm.integrable_mul (φ₂.memLp 2 volume).norm)
      refine tendsto_integral_of_dominated_convergence bound
        (fun n : ℕ => by
          have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          exact (((continuous_star.comp φ₁.continuous).mul
            (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).mul
              (((continuous_norm.pow 2).add continuous_const).rpow_const fun y =>
                Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖y‖) (sq_pos_of_pos hp))))))).mul
            φ₂.continuous).aestronglyMeasurable)
        hbi
        (fun n => by
          filter_upwards [hne0] with x hx
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hker_le : |x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ))| ≤
              ‖x‖⁻¹ ^ 2 := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
            have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
            have hrp : (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ)) ≤ ‖x‖⁻¹ ^ 3 := by
              calc (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ))
                  ≤ (‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnx) (by linarith [sq_nonneg (((n : ℝ) + 1)⁻¹ : ℝ)]) (by norm_num)
                _ = ‖x‖ ^ (-3 : ℝ) := by
                    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]; norm_num
                _ = ‖x‖⁻¹ ^ 3 := by
                    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnx.le,
                      Real.rpow_natCast, inv_pow]
            calc |x j| * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ))
                ≤ ‖x‖ * ‖x‖⁻¹ ^ 3 := mul_le_mul hxj hrp (by positivity) hnx.le
              _ = ‖x‖⁻¹ ^ 2 := by field_simp
          simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, bound]
          by_cases hb : x ∈ ball (0 : Space3) 1
          · rw [indicator_of_mem hb]
            have hm1 : ‖φ₁ x‖ ≤ M1 := BoundedContinuousFunction.norm_coe_le_norm φ₁.toBoundedContinuousFunction x
            have hm2 : ‖φ₂ x‖ ≤ M2 := BoundedContinuousFunction.norm_coe_le_norm φ₂.toBoundedContinuousFunction x
            have h1 : ‖φ₁ x‖ * |x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ))| *
                ‖φ₂ x‖ ≤ M1 * M2 * ‖x‖⁻¹ ^ 2 := by
              calc ‖φ₁ x‖ * |x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ))| * ‖φ₂ x‖
                  ≤ M1 * ‖x‖⁻¹ ^ 2 * M2 := by
                    gcongr
                _ = M1 * M2 * ‖x‖⁻¹ ^ 2 := by ring
            rw [← abs_mul]; exact le_add_of_le_of_nonneg h1 (mul_nonneg (norm_nonneg (φ₁ x)) (norm_nonneg (φ₂ x)))
          · rw [indicator_of_notMem hb, zero_add]
            have hge1 : 1 ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hb)
            have hk1 : ‖x‖⁻¹ ^ 2 ≤ 1 :=
              pow_le_one₀ (inv_nonneg.mpr hnx.le) (inv_le_one_of_one_le₀ hge1)
            have hk2 : |x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ))| ≤ 1 := hker_le.trans hk1
            rw [← abs_mul]
            calc ‖φ₁ x‖ * |x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ))| * ‖φ₂ x‖
                ≤ ‖φ₁ x‖ * 1 * ‖φ₂ x‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (norm_nonneg _)) (norm_nonneg _)
              _ = ‖φ₁ x‖ * ‖φ₂ x‖ := by ring)
        (by
          filter_upwards [hne0] with x hx
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have h0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ) ^ 2) atTop (𝓝 0) := by
            simpa using ((tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2)
          have hr : Tendsto (fun n : ℕ => (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ)))
              atTop (𝓝 ((‖x‖ ^ 3)⁻¹)) := by
            have h1 := (tendsto_const_nhds.add h0).rpow_const (p := -(3 / 2 : ℝ))
              (Or.inl (by rw [add_zero]; exact (sq_pos_of_pos hnx).ne'))
            have h2 : (‖x‖ ^ 2 + 0) ^ (-(3 / 2 : ℝ)) = (‖x‖ ^ 3)⁻¹ := by
              rw [add_zero, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]
              have he3 : ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
              rw [he3, Real.rpow_neg hnx.le, Real.rpow_natCast]
            rwa [h2] at h1
          have hmul : Tendsto
              (fun n : ℕ => x j * (‖x‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-(3 / 2 : ℝ)))
              atTop (𝓝 (x j / ‖x‖ ^ 3)) := by
            rw [div_eq_mul_inv]; exact tendsto_const_nhds.mul hr
          exact (tendsto_const_nhds.mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hmul)).mul tendsto_const_nhds)
    have heq_int := tendsto_nhds_unique (hlimL.congr hreg) hlimR
    rw [← heq_int]
    have hi1 : Integrable (fun x : Space3 =>
        starRingEnd ℂ ((coulombPot (φ₁.toLp 2 volume) : Space3 → ℂ) x) *
          ((((-Complex.I) • (∂_{stdBasis j} φ₂)).toLp 2 volume : Space3 → ℂ) x)) volume :=
      integrable_conj_mul (coulombPot (φ₁.toLp 2 volume))
        (((-Complex.I) • (∂_{stdBasis j} φ₂)).toLp 2 volume)
    have hi2 : Integrable (fun x : Space3 =>
        starRingEnd ℂ ((((-Complex.I) • (∂_{stdBasis j} φ₁)).toLp 2 volume : Space3 → ℂ) x) *
          ((coulombPot (φ₂.toLp 2 volume) : Space3 → ℂ) x)) volume :=
      integrable_conj_mul (((-Complex.I) • (∂_{stdBasis j} φ₁)).toLp 2 volume)
        (coulombPot (φ₂.toLp 2 volume))
    rw [l2_inner_eq, l2_inner_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [coulombPot_ae (inH2_to_inH1 (schwartz_inH2 φ₁)),
      coulombPot_ae (inH2_to_inH1 (schwartz_inH2 φ₂)),
      schwartz_toLp_ae φ₁, schwartz_toLp_ae φ₂,
      schwartz_toLp_ae ((-Complex.I) • (∂_{stdBasis j} φ₁)),
      schwartz_toLp_ae ((-Complex.I) • (∂_{stdBasis j} φ₂))] with x c1 c2 e1 e2 d1 d2
    rw [c1, c2, e1, e2, d1, d2]
    simp only [smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, map_neg,
      Complex.conj_I]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (-(((‖x‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (φ₁ x) * (∂_{stdBasis j} φ₂) x) -
        ((‖x‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ ((∂_{stdBasis j} φ₁) x) * φ₂ x) * hI
  obtain ⟨φ₁, h1u, h1l⟩ := schwartz_dense_H2 hu₁
  obtain ⟨φ₂, h2u, h2l⟩ := schwartz_dense_H2 hu₂
  have hmom_conv : ∀ {ψ : L2Space} (hu : InSobolevH2 ψ) {w : Fin 3 → L2Space}
      (hw : ∀ i, HasMomentum i ψ (w i)) {φ : ℕ → 𝓢(Space3, ℂ)}
      (hfu : Tendsto (fun n => (φ n).toLp 2 volume) atTop (𝓝 ψ))
      (hfl : Tendsto (fun n => freeLap ((φ n).toLp 2 volume)) atTop (𝓝 (freeLap ψ))),
      (∀ i, Tendsto (fun n => ((-Complex.I) • (∂_{stdBasis i} (φ n))).toLp 2 volume)
        atTop (𝓝 (w i))) ∧
      Tendsto (fun n => coulombPot ((φ n).toLp 2 volume)) atTop (𝓝 (coulombPot ψ)) := by
    intro ψ hu w hw φ hfu hfl
    have hmc : ∀ i, Tendsto (fun n => ((-Complex.I) • (∂_{stdBasis i} (φ n))).toLp 2 volume)
        atTop (𝓝 (w i)) := fun i => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd : ∀ n, ‖((-Complex.I) • (∂_{stdBasis i} (φ n))).toLp 2 volume - w i‖ ^ 2 ≤
          ‖(φ n).toLp 2 volume - ψ‖ * ‖freeLap ((φ n).toLp 2 volume) - freeLap ψ‖ := fun n => by
        have hdH : InSobolevH2 ((φ n).toLp 2 volume - ψ) := (hasCoulomb_iff.mp
          (hasCoulomb_sub (hasCoulomb_iff.mpr ⟨schwartz_inH2 (φ n), rfl⟩)
            (hasCoulomb_iff.mpr ⟨hu, rfl⟩))).1
        rw [← freeLap_sub (schwartz_inH2 (φ n)) hu]
        exact mom_sq_le_norm_mul_freeLap hdH
          (fun k => hasMomentum_sub (hasMomentum_schwartz k (φ n)) (hw k)) i
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <| Real.sqrt_le_sqrt (hbd n)) ?_
      have h00 : Tendsto (fun n =>
          ‖(φ n).toLp 2 volume - ψ‖ * ‖freeLap ((φ n).toLp 2 volume) - freeLap ψ‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hfu).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp hfl)
      have hs0 := (Real.continuous_sqrt.tendsto 0).comp h00
      rwa [Real.sqrt_zero] at hs0
    refine ⟨hmc, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hpc : ∀ n, ‖coulombPot ((φ n).toLp 2 volume) - coulombPot ψ‖ ≤
        Real.sqrt (4 * ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (φ n))).toLp 2 volume - w i‖ ^ 2) := fun n => by
      have heq : coulombPot ((φ n).toLp 2 volume) - coulombPot ψ =
          coulombPot ((φ n).toLp 2 volume - ψ) := by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_sub (coulombPot ((φ n).toLp 2 volume)) (coulombPot ψ),
          coulombPot_ae (inH2_to_inH1 (schwartz_inH2 (φ n))),
          coulombPot_ae (inH2_to_inH1 hu),
          coulombPot_ae (fun i => ⟨_, hasMomentum_sub (hasMomentum_schwartz i (φ n)) (hw i)⟩),
          Lp.coeFn_sub ((φ n).toLp 2 volume) ψ] with x es c1 c2 c3 ed
        simp only [Pi.sub_apply] at es ed; rw [es, c1, c2, c3, ed, mul_sub]
      rw [heq]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <| Real.sqrt_le_sqrt
        (coulombPot_norm_sq_le fun i => hasMomentum_sub (hasMomentum_schwartz i (φ n)) (hw i))
    refine squeeze_zero (fun _ => norm_nonneg _) hpc ?_
    have hrad : Tendsto (fun n => 4 * ∑ i : Fin 3,
        ‖((-Complex.I) • (∂_{stdBasis i} (φ n))).toLp 2 volume - w i‖ ^ 2) atTop (𝓝 0) := by
      have hwi : ∀ i : Fin 3, Tendsto (fun n =>
          ‖((-Complex.I) • (∂_{stdBasis i} (φ n))).toLp 2 volume - w i‖ ^ 2) atTop (𝓝 0) :=
        fun i => by have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hmc i)).pow 2; rwa [zero_pow (by norm_num)] at h
      have hss := (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => hwi i).const_mul 4
      simpa using hss
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hrad
    rwa [Real.sqrt_zero] at h0
  obtain ⟨h1m, h1v⟩ := hmom_conv hu₁ hw₁ h1u h1l
  obtain ⟨h2m, h2v⟩ := hmom_conv hu₂ hw₂ h2u h2l
  have hLHS : Tendsto (fun n =>
      Complex.I * ⟪coulombPot ((φ₁ n).toLp 2 volume),
          ((-Complex.I) • (∂_{stdBasis j} (φ₂ n))).toLp 2 volume⟫ -
        Complex.I * ⟪((-Complex.I) • (∂_{stdBasis j} (φ₁ n))).toLp 2 volume,
          coulombPot ((φ₂ n).toLp 2 volume)⟫) atTop
      (𝓝 (Complex.I * ⟪coulombPot ψ₁, w₂ j⟫ - Complex.I * ⟪w₁ j, coulombPot ψ₂⟫)) :=
    ((h1v.inner (h2m j)).const_mul Complex.I).sub (((h1m j).inner h2v).const_mul Complex.I)
  have hRHS : Tendsto (fun n =>
      ∫ x : Space3, starRingEnd ℂ ((φ₁ n) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (φ₂ n) x) atTop
      (𝓝 (∫ x : Space3, starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
        (ψ₂ : Space3 → ℂ) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfl_sub : ∀ n, freeLap ((φ₁ n).toLp 2 volume - ψ₁) =
        freeLap ((φ₁ n).toLp 2 volume) - freeLap ψ₁ := fun n => by
      have hdH : InSobolevH2 ((φ₁ n).toLp 2 volume - ψ₁) := (hasCoulomb_iff.mp
        (hasCoulomb_sub (hasCoulomb_iff.mpr ⟨schwartz_inH2 (φ₁ n), rfl⟩)
          (hasCoulomb_iff.mpr ⟨hu₁, rfl⟩))).1
      apply (ftL2).injective; apply Lp.ext_iff.mpr
      rw [show ftL2 (freeLap ((φ₁ n).toLp 2 volume) - freeLap ψ₁) =
          ftL2 (freeLap ((φ₁ n).toLp 2 volume)) - ftL2 (freeLap ψ₁) from
        map_sub (ftL2) _ _]
      filter_upwards [fourier_freeLap hdH, fourier_freeLap (schwartz_inH2 (φ₁ n)),
        fourier_freeLap hu₁,
        Lp.coeFn_sub (ftL2 (freeLap ((φ₁ n).toLp 2 volume))) (ftL2 (freeLap ψ₁)),
        (show ftL2 ((φ₁ n).toLp 2 volume - ψ₁) = ftL2 ((φ₁ n).toLp 2 volume) - 𝓕 ψ₁ from
          map_sub (ftL2) _ _) ▸
          Lp.coeFn_sub (ftL2 ((φ₁ n).toLp 2 volume)) (ftL2 ψ₁)] with ξ e0 e1 e2 es ed
      simp only [Pi.sub_apply] at es ed; rw [e0, es, e1, e2, ed, mul_sub]
    have hbd : ∀ n,
        ‖(∫ x : Space3, starRingEnd ℂ ((φ₁ n) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (φ₂ n) x) -
          (∫ x : Space3, starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
            (ψ₂ : Space3 → ℂ) x)‖ ≤
        (forceConst * (‖(φ₁ n).toLp 2 volume - ψ₁‖ +
            ‖freeLap ((φ₁ n).toLp 2 volume) - freeLap ψ₁‖) *
          Real.sqrt (∑ i : Fin 3, ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume‖ ^ 2) +
          ‖(φ₁ n).toLp 2 volume - ψ₁‖ * ‖(φ₂ n).toLp 2 volume‖) +
        (forceConst * (‖ψ₁‖ + ‖freeLap ψ₁‖) *
          Real.sqrt (∑ i : Fin 3,
            ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume - w₂ i‖ ^ 2) +
          ‖ψ₁‖ * ‖(φ₂ n).toLp 2 volume - ψ₂‖) := fun n => by
      have hd1H : InSobolevH2 ((φ₁ n).toLp 2 volume - ψ₁) := (hasCoulomb_iff.mp
        (hasCoulomb_sub (hasCoulomb_iff.mpr ⟨schwartz_inH2 (φ₁ n), rfl⟩)
          (hasCoulomb_iff.mpr ⟨hu₁, rfl⟩))).1
      obtain ⟨hiA, hbA⟩ := force_pair_integrable_and_bound j hd1H
        (fun i => hasMomentum_schwartz i (φ₂ n))
      obtain ⟨hiB, hbB⟩ := force_pair_integrable_and_bound j hu₁
        (fun i => hasMomentum_sub (hasMomentum_schwartz i (φ₂ n)) (hw₂ i))
      obtain ⟨hi1, _⟩ := force_pair_integrable_and_bound j (schwartz_inH2 (φ₁ n))
        (fun i => hasMomentum_schwartz i (φ₂ n))
      obtain ⟨hi2, _⟩ := force_pair_integrable_and_bound j hu₁ hw₂
      have heq1 : ∫ x : Space3, starRingEnd ℂ ((φ₁ n) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (φ₂ n) x =
          ∫ x : Space3, starRingEnd ℂ (((φ₁ n).toLp 2 volume : Space3 → ℂ) x) *
            ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (((φ₂ n).toLp 2 volume : Space3 → ℂ) x) := by
        refine integral_congr_ae ?_
        filter_upwards [schwartz_toLp_ae (φ₁ n), schwartz_toLp_ae (φ₂ n)] with x e1 e2
        rw [e1, e2]
      have hsplit : (∫ x, starRingEnd ℂ (((φ₁ n).toLp 2 volume : Space3 → ℂ) x) *
            ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (((φ₂ n).toLp 2 volume : Space3 → ℂ) x)) -
          (∫ x, starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
            (ψ₂ : Space3 → ℂ) x) =
          (∫ x, starRingEnd ℂ ((((φ₁ n).toLp 2 volume - ψ₁ : L2Space) : Space3 → ℂ) x) *
            ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (((φ₂ n).toLp 2 volume : Space3 → ℂ) x)) +
          (∫ x, starRingEnd ℂ ((ψ₁ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
            ((((φ₂ n).toLp 2 volume - ψ₂ : L2Space) : Space3 → ℂ) x)) := by
        refine ((integral_sub hi1 hi2).symm).trans (Eq.trans ?_ (integral_add hiA hiB))
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((φ₁ n).toLp 2 volume) ψ₁,
          Lp.coeFn_sub ((φ₂ n).toLp 2 volume) ψ₂] with x s1 s2
        simp only [Pi.sub_apply] at s1 s2; rw [s1, s2, map_sub]; ring
      rw [hfl_sub n] at hbA; rw [heq1, hsplit]
      exact (norm_add_le _ _).trans (add_le_add hbA hbB)
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have hz1 := tendsto_iff_norm_sub_tendsto_zero.mp h1u
    have hz1l := tendsto_iff_norm_sub_tendsto_zero.mp h1l
    have hz2 := tendsto_iff_norm_sub_tendsto_zero.mp h2u
    have htA : Tendsto (fun n =>
        forceConst * (‖(φ₁ n).toLp 2 volume - ψ₁‖ +
            ‖freeLap ((φ₁ n).toLp 2 volume) - freeLap ψ₁‖) *
          Real.sqrt (∑ i : Fin 3, ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume‖ ^ 2) +
          ‖(φ₁ n).toLp 2 volume - ψ₁‖ * ‖(φ₂ n).toLp 2 volume‖) atTop (𝓝 0) := by
      have h12 : Tendsto (fun n => ‖(φ₁ n).toLp 2 volume - ψ₁‖ +
          ‖freeLap ((φ₁ n).toLp 2 volume) - freeLap ψ₁‖) atTop (𝓝 0) := by
        have h := hz1.add hz1l; rwa [add_zero] at h
      have hm2 : Tendsto (fun n => Real.sqrt (∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume‖ ^ 2)) atTop
          (𝓝 (Real.sqrt (∑ i : Fin 3, ‖w₂ i‖ ^ 2))) :=
        (Real.continuous_sqrt.tendsto (∑ i : Fin 3, ‖w₂ i‖ ^ 2)).comp
          (tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
            ((continuous_norm.tendsto (w₂ i)).comp (h2m i)).pow 2)
      have ha := ((h12.const_mul forceConst).mul hm2).add
        (hz1.mul ((continuous_norm.tendsto ψ₂).comp h2u))
      rwa [mul_zero, zero_mul, zero_mul, add_zero] at ha
    have htB : Tendsto (fun n =>
        forceConst * (‖ψ₁‖ + ‖freeLap ψ₁‖) *
          Real.sqrt (∑ i : Fin 3,
            ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume - w₂ i‖ ^ 2) +
          ‖ψ₁‖ * ‖(φ₂ n).toLp 2 volume - ψ₂‖) atTop (𝓝 0) := by
      have hzm : Tendsto (fun n => Real.sqrt (∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume - w₂ i‖ ^ 2)) atTop (𝓝 0) := by
        have hss : Tendsto (fun n => ∑ i : Fin 3,
            ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume - w₂ i‖ ^ 2) atTop (𝓝 0) := by
          have hwi : ∀ i : Fin 3, Tendsto (fun n =>
              ‖((-Complex.I) • (∂_{stdBasis i} (φ₂ n))).toLp 2 volume - w₂ i‖ ^ 2) atTop (𝓝 0) :=
            fun i => by have h := (tendsto_iff_norm_sub_tendsto_zero.mp (h2m i)).pow 2; rwa [zero_pow (by norm_num)] at h
          have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => hwi i
          rwa [Finset.sum_const_zero] at ht
        have h0 := (Real.continuous_sqrt.tendsto 0).comp hss
        rwa [Real.sqrt_zero] at h0
      simpa using (tendsto_const_nhds.mul hzm).add (tendsto_const_nhds.mul hz2)
    simpa using htA.add htB
  exact tendsto_nhds_unique (hLHS.congr fun n => hsch (φ₁ n) (φ₂ n)) hRHS

set_option maxHeartbeats 400000 in
private lemma force_integral_continuous {U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space}
    (hU : IsCoulombEvolution U) (j : Fin 3)
    {φ u : L2Space} (hφ : InSobolevH2 φ) {pu : Fin 3 → L2Space}
    (hpu : ∀ i, HasMomentum i u (pu i)) :
    Continuous (fun s : ℝ => ∫ x : Space3, coulombForceIntegrand U j φ u s x) := by
  have hH2_case : ∀ {v : L2Space}, InSobolevH2 v →
      Continuous (fun s : ℝ => ∫ x : Space3, coulombForceIntegrand U j φ v s x) := by
    intro v hv
    let k := freeLap φ + coulombPot φ
    let h := freeLap v + coulombPot v
    have Hφ : HasCoulombHamiltonian φ k := hasCoulomb_iff.mpr ⟨hφ, rfl⟩
    have Hv : HasCoulombHamiltonian v h := hasCoulomb_iff.mpr ⟨hv, rfl⟩
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ s : ℝ,
        ‖(∫ x, coulombForceIntegrand U j φ v s x) -
          (∫ x, coulombForceIntegrand U j φ v s₀ x)‖ ≤
        (forceConst * (9 * ‖U s φ - U s₀ φ‖ + 2 * ‖U s k - U s₀ k‖) *
            Real.sqrt (‖v‖ * ‖h‖) + ‖U s φ - U s₀ φ‖ * ‖v‖) +
        (forceConst * (9 * ‖φ‖ + 2 * ‖k‖) *
            Real.sqrt (‖U s v - U s₀ v‖ * ‖U s h - U s₀ h‖) +
          ‖φ‖ * ‖U s v - U s₀ v‖) := fun s => by
      have Hφs := evolution_preserves_H hU Hφ s
      have Hφ0 := evolution_preserves_H hU Hφ s₀
      have Hvs := evolution_preserves_H hU Hv s
      have Hv0 := evolution_preserves_H hU Hv s₀
      have Hφd := hasCoulomb_sub Hφs Hφ0
      have Hvd := hasCoulomb_sub Hvs Hv0
      choose wvs hwvs using inH2_to_inH1 (hasCoulomb_iff.mp Hvs).1
      choose wv0 hwv0 using inH2_to_inH1 (hasCoulomb_iff.mp Hv0).1
      have hwvd : ∀ i, HasMomentum i (U s v - U s₀ v) (wvs i - wv0 i) :=
        fun i => hasMomentum_sub (hwvs i) (hwv0 i)
      obtain ⟨hiA, hbA⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφd).1 hwvs
      obtain ⟨hiB, hbB⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφ0).1 hwvd
      obtain ⟨hi1, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hwvs
      obtain ⟨hi2, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφ0).1 hwv0
      have hsplit : (∫ x, coulombForceIntegrand U j φ v s x) -
          (∫ x, coulombForceIntegrand U j φ v s₀ x) =
          (∫ x, starRingEnd ℂ (((U s φ - U s₀ φ : L2Space) : Space3 → ℂ) x) *
            ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * ((U s v : Space3 → ℂ) x)) +
          (∫ x, starRingEnd ℂ ((U s₀ φ : Space3 → ℂ) x) *
            ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (((U s v - U s₀ v : L2Space) : Space3 → ℂ) x)) := by
        have heq1 := (integral_sub (f := coulombForceIntegrand U j φ v s) (g := coulombForceIntegrand U j φ v s₀) hi1 hi2).symm
        have heq2 := integral_add hiA hiB
        refine heq1.trans (Eq.trans ?_ heq2)
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (U s φ) (U s₀ φ), Lp.coeFn_sub (U s v) (U s₀ v)] with x a b
        simp only [coulombForceIntegrand, Pi.sub_apply] at a b ⊢; rw [a, b, map_sub]; ring
      have h1 : ‖U s φ - U s₀ φ‖ + ‖freeLap (U s φ - U s₀ φ)‖ ≤
          9 * ‖U s φ - U s₀ φ‖ + 2 * ‖U s k - U s₀ k‖ := by
        linarith [freeLap_le_coulomb Hφd]
      have h2 : ‖U s₀ φ‖ + ‖freeLap (U s₀ φ)‖ ≤ 9 * ‖φ‖ + 2 * ‖k‖ := by
        have := freeLap_le_coulomb Hφ0
        simp only [LinearIsometryEquiv.norm_map] at this ⊢; linarith
      have h3 : Real.sqrt (∑ i : Fin 3, ‖wvs i‖ ^ 2) ≤ Real.sqrt (‖v‖ * ‖h‖) :=
        Real.sqrt_le_sqrt ((hasCoulomb_mom_sq_le Hvs hwvs).trans
          (((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans_eq
            (by simp)))
      have h4 : Real.sqrt (∑ i : Fin 3, ‖wvs i - wv0 i‖ ^ 2) ≤
          Real.sqrt (‖U s v - U s₀ v‖ * ‖U s h - U s₀ h‖) :=
        Real.sqrt_le_sqrt ((hasCoulomb_mom_sq_le Hvd hwvd).trans
          ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)))
      have hfc0 : 0 ≤ forceConst := mul_nonneg (mul_nonneg two_pos.le sobolevConst_nonneg)
        (Real.sqrt_nonneg _)
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add (hbA.trans ?_) (hbB.trans ?_))
      · have hev : ‖U s v‖ = ‖v‖ := LinearIsometryEquiv.norm_map _ _
        rw [hev]
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h1 hfc0) h3
          (Real.sqrt_nonneg _) (by positivity)) le_rfl
      · have heφ : ‖U s₀ φ‖ * ‖U s v - U s₀ v‖ ≤ ‖φ‖ * ‖U s v - U s₀ v‖ := by
          rw [LinearIsometryEquiv.norm_map]
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h2 hfc0) h4
          (Real.sqrt_nonneg _) (by positivity)) heφ
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have zφ := tendsto_iff_norm_sub_tendsto_zero.mp ((hU.2.2.1 φ).continuousAt (x := s₀))
    have zk := tendsto_iff_norm_sub_tendsto_zero.mp ((hU.2.2.1 k).continuousAt (x := s₀))
    have zv := tendsto_iff_norm_sub_tendsto_zero.mp ((hU.2.2.1 v).continuousAt (x := s₀))
    have zh := tendsto_iff_norm_sub_tendsto_zero.mp ((hU.2.2.1 h).continuousAt (x := s₀))
    have zφk : Tendsto (fun s => 9 * ‖U s φ - U s₀ φ‖ + 2 * ‖U s k - U s₀ k‖) (𝓝 s₀) (𝓝 0) := by
      simpa using (zφ.const_mul 9).add (zk.const_mul 2)
    have t1 : Tendsto (fun s =>
        forceConst * (9 * ‖U s φ - U s₀ φ‖ + 2 * ‖U s k - U s₀ k‖) * Real.sqrt (‖v‖ * ‖h‖) +
          ‖U s φ - U s₀ φ‖ * ‖v‖) (𝓝 s₀) (𝓝 0) := by
      simpa using ((zφk.const_mul forceConst).mul_const (Real.sqrt (‖v‖ * ‖h‖))).add (zφ.mul_const ‖v‖)
    have zvh : Tendsto (fun s => Real.sqrt (‖U s v - U s₀ v‖ * ‖U s h - U s₀ h‖)) (𝓝 s₀) (𝓝 0) := by
      have hp : Tendsto (fun s => ‖U s v - U s₀ v‖ * ‖U s h - U s₀ h‖) (𝓝 s₀) (𝓝 0) := by
        simpa using zv.mul zh
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hp
      rwa [Real.sqrt_zero] at h0
    have t2 : Tendsto (fun s =>
        forceConst * (9 * ‖φ‖ + 2 * ‖k‖) * Real.sqrt (‖U s v - U s₀ v‖ * ‖U s h - U s₀ h‖) +
          ‖φ‖ * ‖U s v - U s₀ v‖) (𝓝 s₀) (𝓝 0) := by
      simpa using (zvh.const_mul (forceConst * (9 * ‖φ‖ + 2 * ‖k‖))).add (zv.const_mul ‖φ‖)
    simpa using t1.add t2
  obtain ⟨ψ, hψu, hψw⟩ := schwartz_dense_H1 hpu
  let k := freeLap φ + coulombPot φ
  have Hφ : HasCoulombHamiltonian φ k := hasCoulomb_iff.mpr ⟨hφ, rfl⟩
  have hfc0 : 0 ≤ forceConst := mul_nonneg (mul_nonneg two_pos.le sobolevConst_nonneg)
    (Real.sqrt_nonneg _)
  have hunif : TendstoUniformly
      (fun n s => ∫ x, coulombForceIntegrand U j φ ((ψ n).toLp 2 volume) s x)
      (fun s => ∫ x, coulombForceIntegrand U j φ u s x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let err : ℕ → ℝ := fun n =>
      forceConst * (9 * ‖φ‖ + 2 * ‖k‖) *
        Real.sqrt (2 * ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
          ‖(ψ n).toLp 2 volume - u‖ ^ 2) +
      ‖φ‖ * ‖(ψ n).toLp 2 volume - u‖
    have herr : Tendsto err atTop (𝓝 0) := by
      have zu := tendsto_iff_norm_sub_tendsto_zero.mp hψu
      have zw : ∀ i, Tendsto (fun n =>
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2) atTop (𝓝 0) :=
        fun i => by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hψw i)).pow 2
      have zsum : Tendsto (fun n => ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => zw i
      have zu2 : Tendsto (fun n => ‖(ψ n).toLp 2 volume - u‖ ^ 2) atTop (𝓝 0) := by
        simpa using zu.pow 2
      have zrad : Tendsto (fun n => 2 * ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
          ‖(ψ n).toLp 2 volume - u‖ ^ 2) atTop (𝓝 0) := by
        simpa using (zsum.const_mul 2).add zu2
      have zsq : Tendsto (fun n => Real.sqrt (2 * ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
          ‖(ψ n).toLp 2 volume - u‖ ^ 2)) atTop (𝓝 0) := by
        have h0 := (Real.continuous_sqrt.tendsto 0).comp zrad
        rwa [Real.sqrt_zero] at h0
      simpa [err] using (tendsto_const_nhds.mul zsq).add (tendsto_const_nhds.mul zu)
    filter_upwards [herr.eventually (gt_mem_nhds hε)] with n hn s
    rw [dist_eq_norm, norm_sub_rev]
    have Hφs := evolution_preserves_H hU Hφ s
    have hdm : ∀ i, HasMomentum i ((ψ n).toLp 2 volume - u)
        (((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i) :=
      fun i => hasMomentum_sub (hasMomentum_schwartz i (ψ n)) (hpu i)
    obtain ⟨wds, hwds, hwds_le⟩ := evolution_preserves_H1 hU hdm s
    obtain ⟨w1, hw1, _⟩ := evolution_preserves_H1 hU (fun i => hasMomentum_schwartz i (ψ n)) s
    obtain ⟨w2, hw2, _⟩ := evolution_preserves_H1 hU hpu s
    obtain ⟨hi1, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hw1
    obtain ⟨hi2, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hw2
    obtain ⟨_, hbd⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hwds
    have hsub : (∫ x, coulombForceIntegrand U j φ ((ψ n).toLp 2 volume) s x) -
        (∫ x, coulombForceIntegrand U j φ u s x) =
        ∫ x, starRingEnd ℂ ((U s φ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
          ((U s ((ψ n).toLp 2 volume - u) : Space3 → ℂ) x) := by
      rw [← integral_sub (f := coulombForceIntegrand U j φ ((ψ n).toLp 2 volume) s) (g := coulombForceIntegrand U j φ u s) hi1 hi2]
      refine integral_congr_ae ?_
      have : U s ((ψ n).toLp 2 volume - u) = U s ((ψ n).toLp 2 volume) - U s u := map_sub _ _ _
      rw [this]
      filter_upwards [Lp.coeFn_sub (U s ((ψ n).toLp 2 volume)) (U s u)] with x hx
      simp only [coulombForceIntegrand, Pi.sub_apply] at hx ⊢; rw [hx]; ring
    have hfl_b : ‖U s φ‖ + ‖freeLap (U s φ)‖ ≤ 9 * ‖φ‖ + 2 * ‖k‖ := by
      have := freeLap_le_coulomb Hφs; simp only [LinearIsometryEquiv.norm_map] at this ⊢; linarith
    rw [hsub]
    refine lt_of_le_of_lt (hbd.trans ?_) hn
    have hne1 : ‖U s φ‖ = ‖φ‖ := LinearIsometryEquiv.norm_map _ _
    have hne2 : ‖U s ((ψ n).toLp 2 volume - u)‖ = ‖(ψ n).toLp 2 volume - u‖ := LinearIsometryEquiv.norm_map _ _
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hfl_b hfc0)
      (Real.sqrt_le_sqrt hwds_le) (Real.sqrt_nonneg _) (by positivity)) (by rw [hne1, hne2])
  exact hunif.continuous (Frequently.of_forall fun n => hH2_case (schwartz_inH2 (ψ n)))

private lemma l2_hasDerivAt_inner {f g : ℝ → L2Space} {f' g' : L2Space} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r : ℝ => ⟪f r, g r⟫) (⟪f', g s⟫ + ⟪f s, g'⟫) s := by
  rw [add_comm]; exact HasDerivAt.inner ℂ hf hg

set_option maxHeartbeats 800000 in
private lemma duhamel_momentum {U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space} (hU : IsCoulombEvolution U)
    (t : ℝ) (j : Fin 3) {u : L2Space} {pu wt : Fin 3 → L2Space}
    (hpu : ∀ i, HasMomentum i u (pu i)) (hwt : ∀ i, HasMomentum i (U t u) (wt i)) :
    HasCoulombForceIntegral U t j u ((U t).symm (wt j) - pu j) := by
  have hD2 : ∀ {φ v hφ hv kφ kv : L2Space},
      HasCoulombHamiltonian φ hφ → HasCoulombHamiltonian hφ kφ →
      HasCoulombHamiltonian v hv → HasCoulombHamiltonian hv kv →
      ∀ {pv wvt : Fin 3 → L2Space},
        (∀ i, HasMomentum i v (pv i)) → (∀ i, HasMomentum i (U t v) (wvt i)) →
        ⟪U t φ, wvt j⟫ - ⟪φ, pv j⟫ =
          ∫ s in (0 : ℝ)..t, ∫ x : Space3, coulombForceIntegrand U j φ v s x := by
    intro φ v hφ hv kφ kv Hφ Hhφ Hv Hhv pv wvt hpv hwvt
    have hmom_ex : ∀ s : ℝ, ∀ {z hz : L2Space}, HasCoulombHamiltonian z hz →
        ∃ wz : Fin 3 → L2Space, ∀ i, HasMomentum i (U s z) (wz i) := fun s {_ _} H =>
      ⟨fun i => Classical.choose (inH2_to_inH1 (hasCoulomb_iff.mp (evolution_preserves_H hU H s)).1 i),
       fun i => Classical.choose_spec (inH2_to_inH1 (hasCoulomb_iff.mp (evolution_preserves_H hU H s)).1 i)⟩
    choose wvs hwvs using fun s => hmom_ex s Hv
    choose wφs hwφs using fun s => hmom_ex s Hφ
    have hmom_deriv : ∀ {z hz kz : L2Space} (Hz : HasCoulombHamiltonian z hz)
        (Hhz : HasCoulombHamiltonian hz kz) (wz : ℝ → Fin 3 → L2Space)
        (hwz : ∀ s i, HasMomentum i (U s z) (wz s i)) (s : ℝ),
        ∃ wh : Fin 3 → L2Space, (∀ i, HasMomentum i (U s hz) (wh i)) ∧
          HasDerivAt (fun r : ℝ => wz r j) ((-Complex.I) • wh j) s := by
      intro z hz kz Hz Hhz wz hwz s
      obtain ⟨wh, hwh⟩ := hmom_ex s Hhz
      refine ⟨wh, hwh, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hzs : Tendsto (fun r : ℝ => (r - s)⁻¹ • (U r z - U s z)) (𝓝[≠] s)
          (𝓝 ((-Complex.I) • U s hz)) := by
        have h0 := (hU.2.2.2 (U s z) (U s hz)).mpr (evolution_preserves_H hU Hz s)
        have hmap : Tendsto (fun r : ℝ => r - s) (𝓝[≠] s) (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by
               have hsub : Tendsto (fun r : ℝ => r - s) (𝓝 s) (𝓝 (s - s)) :=
                 (continuous_id.sub continuous_const).tendsto s
               rw [sub_self] at hsub
               exact hsub.mono_left nhdsWithin_le_nhds,
             eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r hr => sub_ne_zero.mpr hr)⟩
        refine (h0.comp hmap).congr fun r => ?_
        dsimp only [Function.comp_apply]
        have hr_eq : U r z = U (r - s) (U s z) := by
          have := congr_arg (fun E : L2Space ≃ₗᵢ[ℂ] L2Space => E z) (hU.2.1 (r - s) s)
          simpa using this
        rw [hr_eq, ← Complex.ofReal_inv]; rfl
      have hhzs : Tendsto (fun r : ℝ => (r - s)⁻¹ • (U r hz - U s hz)) (𝓝[≠] s)
          (𝓝 ((-Complex.I) • U s kz)) := by
        have h0 := (hU.2.2.2 (U s hz) (U s kz)).mpr (evolution_preserves_H hU Hhz s)
        have hmap : Tendsto (fun r : ℝ => r - s) (𝓝[≠] s) (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by
               have hsub : Tendsto (fun r : ℝ => r - s) (𝓝 s) (𝓝 (s - s)) :=
                 (continuous_id.sub continuous_const).tendsto s
               rw [sub_self] at hsub
               exact hsub.mono_left nhdsWithin_le_nhds,
             eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r hr => sub_ne_zero.mpr hr)⟩
        refine (h0.comp hmap).congr fun r => ?_
        dsimp only [Function.comp_apply]
        have hr_eq : U r hz = U (r - s) (U s hz) := by
          have := congr_arg (fun E : L2Space ≃ₗᵢ[ℂ] L2Space => E hz) (hU.2.1 (r - s) s)
          simpa using this
        rw [hr_eq, ← Complex.ofReal_inv]; rfl
      have hle : ∀ r : ℝ,
          ‖slope (fun τ => wz τ j) s r - (-Complex.I) • wh j‖ ≤
            Real.sqrt (‖(r - s)⁻¹ • (U r z - U s z) - (-Complex.I) • U s hz‖ *
              ‖(r - s)⁻¹ • (U r hz - U s hz) - (-Complex.I) • U s kz‖) := fun r => by
        let dz := (r - s)⁻¹ • (U r z - U s z) - (-Complex.I) • U s hz
        let dhz := (r - s)⁻¹ • (U r hz - U s hz) - (-Complex.I) • U s kz
        have Hdz : HasCoulombHamiltonian dz dhz := by
          have h1 : HasCoulombHamiltonian ((r - s)⁻¹ • (U r z - U s z)) ((r - s)⁻¹ • (U r hz - U s hz)) :=
            hasCoulomb_smul (((r - s)⁻¹ : ℝ) : ℂ)
              (hasCoulomb_sub (evolution_preserves_H hU Hz r) (evolution_preserves_H hU Hz s))
          exact hasCoulomb_sub h1 (hasCoulomb_smul (-Complex.I) (evolution_preserves_H hU Hhz s))
        have hmdz : ∀ i, HasMomentum i dz
            ((r - s)⁻¹ • (wz r i - wz s i) - (-Complex.I) • wh i) := fun i => by
          have h1 : HasMomentum i ((r - s)⁻¹ • (U r z - U s z)) ((r - s)⁻¹ • (wz r i - wz s i)) :=
            hasMomentum_smul (((r - s)⁻¹ : ℝ) : ℂ) (hasMomentum_sub (hwz r i) (hwz s i))
          exact hasMomentum_sub h1 (hasMomentum_smul (-Complex.I) (hwh i))
        have hsq : ‖(r - s)⁻¹ • (wz r j - wz s j) - (-Complex.I) • wh j‖ ^ 2 ≤
            ‖dz‖ * ‖dhz‖ :=
          (Finset.single_le_sum (f := fun i : Fin 3 => ‖(r - s)⁻¹ • (wz r i - wz s i) - (-Complex.I) • wh i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
            ((hasCoulomb_mom_sq_le Hdz hmdz).trans
              ((Complex.re_le_norm _).trans (norm_inner_le_norm dz dhz)))
        rw [slope_def_module, ← Real.sqrt_sq (norm_nonneg ((r - s)⁻¹ • (wz r j - wz s j) - (-Complex.I) • wh j))]
        exact Real.sqrt_le_sqrt hsq
      refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
      have hprod := (tendsto_iff_norm_sub_tendsto_zero.mp hzs).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hhzs)
      rw [mul_zero] at hprod
      have hsq0 := (Real.continuous_sqrt.tendsto 0).comp hprod
      rwa [Real.sqrt_zero] at hsq0
    have hUderiv : ∀ {z hz : L2Space} (Hz : HasCoulombHamiltonian z hz) (s : ℝ),
        HasDerivAt (fun r : ℝ => U r z) ((-Complex.I) • U s hz) s := by
      intro z hz Hz s
      rw [hasDerivAt_iff_tendsto_slope]
      have h0 := (hU.2.2.2 (U s z) (U s hz)).mpr (evolution_preserves_H hU Hz s)
      have hmap : Tendsto (fun r : ℝ => r - s) (𝓝[≠] s) (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by
             have hsub : Tendsto (fun r : ℝ => r - s) (𝓝 s) (𝓝 (s - s)) :=
               (continuous_id.sub continuous_const).tendsto s
             rw [sub_self] at hsub
             exact hsub.mono_left nhdsWithin_le_nhds,
           eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r hr => sub_ne_zero.mpr hr)⟩
      refine (h0.comp hmap).congr fun r => ?_
      dsimp only [Function.comp_apply, slope_def_module]
      have hr_eq : U r z = U (r - s) (U s z) := by
        have := congr_arg (fun E : L2Space ≃ₗᵢ[ℂ] L2Space => E z) (hU.2.1 (r - s) s)
        simpa using this
      rw [hr_eq, ← Complex.ofReal_inv]; rfl
    have hg_deriv : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ => ⟪U r φ, wvs r j⟫)
          (∫ x : Space3, coulombForceIntegrand U j φ v s x) s := fun s => by
      obtain ⟨whv, hwhv, hdwv⟩ := hmom_deriv Hv Hhv wvs hwvs s
      have hdφ := hUderiv Hφ s
      have hdin := l2_hasDerivAt_inner hdφ hdwv
      have heq_d : ⟪(-Complex.I) • U s hφ, wvs s j⟫ + ⟪U s φ, (-Complex.I) • whv j⟫ =
          ∫ x : Space3, coulombForceIntegrand U j φ v s x := by
        have hcomm := coulomb_commutator j (evolution_preserves_H hU Hφ s)
          (evolution_preserves_H hU Hv s) (hwφs s) (hwvs s)
        have hsym := hasMomentum_symm (hwφs s j) (hwhv j)
        have h1 : ⟪(-Complex.I) • U s hφ, wvs s j⟫ = Complex.I * ⟪U s hφ, wvs s j⟫ := by
          rw [inner_smul_left, map_neg, Complex.conj_I, neg_neg]
        have h2 : ⟪U s φ, (-Complex.I) • whv j⟫ = -(Complex.I * ⟪wφs s j, U s hv⟫) := by
          rw [inner_smul_right, ← hsym, neg_mul]
        exact (congr_arg₂ (· + ·) h1 h2).trans ((sub_eq_add_neg _ _).symm.trans hcomm)
      rwa [heq_d] at hdin
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hg_deriv s)
      ((force_integral_continuous hU j (hasCoulomb_iff.mp Hφ).1 hpv).intervalIntegrable 0 t)
    have h0eq : wvs 0 j = pv j :=
      hasMomentum_unique (by simpa [hU.1] using hwvs 0 j) (hpv j)
    have hteq : wvs t j = wvt j := hasMomentum_unique (hwvs t j) (hwvt j)
    rw [h0eq, hteq, hU.1] at hftc; change _ = ⟪U t φ, wvt j⟫ - ⟪φ, pv j⟫ at hftc
    exact hftc.symm
  have hH2 : ∀ {φ v : L2Space} (hφ : InSobolevH2 φ) (hv : InSobolevH2 v)
      {pv wvt : Fin 3 → L2Space}
      (hpv : ∀ i, HasMomentum i v (pv i)) (hwvt : ∀ i, HasMomentum i (U t v) (wvt i)),
      ⟪U t φ, wvt j⟫ - ⟪φ, pv j⟫ =
        ∫ s in (0 : ℝ)..t, ∫ x : Space3, coulombForceIntegrand U j φ v s x := by
    intro φ v hφ hv pv wvt hpv hwvt
    let hφ1 := freeLap φ + coulombPot φ
    let hv1 := freeLap v + coulombPot v
    have Hφ : HasCoulombHamiltonian φ hφ1 := hasCoulomb_iff.mpr ⟨hφ, rfl⟩
    have Hv : HasCoulombHamiltonian v hv1 := hasCoulomb_iff.mpr ⟨hv, rfl⟩
    let φn : ℕ → L2Space := fun n => (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) φ
    let vn : ℕ → L2Space := fun n => (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) v
    let hφn : ℕ → L2Space := fun n => (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) hφ1
    let hvn : ℕ → L2Space := fun n => (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) hv1
    have Hφn : ∀ n, HasCoulombHamiltonian (φn n) (hφn n) := fun n => by
      have Hs := hasCoulomb_smul (μSeq n : ℂ) (coulombRes_spec (μSeq n) (μSeq_ge4 n) φ)
      have he : hφn n = (μSeq n : ℂ) • (φ - (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) φ) := by
        have hy := (yosidaH_on_domain Hφ n).symm
        simpa only [yosidaH, smul_apply, sub_apply, one_apply_eq_self] using hy
      rwa [← he] at Hs
    have Hhφn : ∀ n, HasCoulombHamiltonian (hφn n)
        ((μSeq n : ℂ) • (hφ1 - (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) hφ1)) :=
      fun n => hasCoulomb_smul _ (coulombRes_spec _ _ hφ1)
    have Hvn : ∀ n, HasCoulombHamiltonian (vn n) (hvn n) := fun n => by
      have Hs := hasCoulomb_smul (μSeq n : ℂ) (coulombRes_spec (μSeq n) (μSeq_ge4 n) v)
      have he : hvn n = (μSeq n : ℂ) • (v - (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) v) := by
        have hy := (yosidaH_on_domain Hv n).symm
        simpa only [yosidaH, smul_apply, sub_apply, one_apply_eq_self] using hy
      rwa [← he] at Hs
    have Hhvn : ∀ n, HasCoulombHamiltonian (hvn n)
        ((μSeq n : ℂ) • (hv1 - (μSeq n : ℂ) • coulombRes (μSeq n) (μSeq_ge4 n) hv1)) :=
      fun n => hasCoulomb_smul _ (coulombRes_spec _ _ hv1)
    let pvn : ℕ → Fin 3 → L2Space := fun n i =>
      Classical.choose (inH2_to_inH1 (hasCoulomb_iff.mp (Hvn n)).1 i)
    have hpvn : ∀ n i, HasMomentum i (vn n) (pvn n i) := fun n i =>
      Classical.choose_spec (inH2_to_inH1 (hasCoulomb_iff.mp (Hvn n)).1 i)
    let wvnt : ℕ → Fin 3 → L2Space := fun n i =>
      Classical.choose (inH2_to_inH1 (hasCoulomb_iff.mp (evolution_preserves_H hU (Hvn n) t)).1 i)
    have hwvnt : ∀ n i, HasMomentum i (U t (vn n)) (wvnt n i) := fun n i =>
      Classical.choose_spec (inH2_to_inH1 (hasCoulomb_iff.mp (evolution_preserves_H hU (Hvn n) t)).1 i)
    have hpvn_lim : ∀ i, Tendsto (fun n => pvn n i) atTop (𝓝 (pv i)) := fun i => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => show ‖pvn n i - pv i‖ ≤ Real.sqrt (‖vn n - v‖ * ‖hvn n - hv1‖) from by
          exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <| Real.sqrt_le_sqrt
            ((Finset.single_le_sum (f := fun a : Fin 3 => ‖pvn n a - pv a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
              ((hasCoulomb_mom_sq_le (hasCoulomb_sub (Hvn n) Hv)
                (fun a => hasMomentum_sub (hpvn n a) (hpv a))).trans
                ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))))) ?_
      have h00 : Tendsto (fun n => ‖vn n - v‖ * ‖hvn n - hv1‖) atTop (𝓝 0) := by
        have hm := (tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto v)).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto hv1))
        rwa [mul_zero] at hm
      have h0 := (Real.continuous_sqrt.tendsto 0).comp h00
      rwa [Real.sqrt_zero] at h0
    have hwvnt_lim : ∀ i, Tendsto (fun n => wvnt n i) atTop (𝓝 (wvt i)) := fun i => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun n => show ‖wvnt n i - wvt i‖ ≤ Real.sqrt (‖vn n - v‖ * ‖hvn n - hv1‖) from by
          have Hsub := hasCoulomb_sub (evolution_preserves_H hU (Hvn n) t)
            (evolution_preserves_H hU Hv t)
          have hnorm_eq : ‖U t (vn n) - U t v‖ * ‖U t (hvn n) - U t hv1‖ =
              ‖vn n - v‖ * ‖hvn n - hv1‖ := by
            rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          rw [← hnorm_eq]
          exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <| Real.sqrt_le_sqrt
            ((Finset.single_le_sum (f := fun a : Fin 3 => ‖wvnt n a - wvt a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
              ((hasCoulomb_mom_sq_le Hsub
                (fun a => hasMomentum_sub (hwvnt n a) (hwvt a))).trans
                ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))))) ?_
      have h00 : Tendsto (fun n => ‖vn n - v‖ * ‖hvn n - hv1‖) atTop (𝓝 0) := by
        have hm := (tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto v)).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto hv1))
        rwa [mul_zero] at hm
      have h0 := (Real.continuous_sqrt.tendsto 0).comp h00
      rwa [Real.sqrt_zero] at h0
    have hL : Tendsto (fun n => ⟪U t (φn n), wvnt n j⟫ - ⟪φn n, pvn n j⟫) atTop
        (𝓝 (⟪U t φ, wvt j⟫ - ⟪φ, pv j⟫)) :=
      ((((U t).continuous.tendsto φ).comp (yosida_approx_tendsto φ)).inner (hwvnt_lim j)).sub
        ((yosida_approx_tendsto φ).inner (hpvn_lim j))
    have hR : Tendsto
        (fun n => ∫ s in (0 : ℝ)..t, ∫ x, coulombForceIntegrand U j (φn n) (vn n) s x) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, ∫ x, coulombForceIntegrand U j φ v s x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hfc0 : 0 ≤ forceConst := mul_nonneg (mul_nonneg two_pos.le sobolevConst_nonneg)
        (Real.sqrt_nonneg _)
      let err : ℕ → ℝ := fun n =>
        (forceConst * (9 * ‖φn n - φ‖ + 2 * ‖hφn n - hφ1‖) *
            Real.sqrt (‖vn n‖ * ‖hvn n‖) + ‖φn n - φ‖ * ‖vn n‖) +
        (forceConst * (9 * ‖φ‖ + 2 * ‖hφ1‖) *
            Real.sqrt (‖vn n - v‖ * ‖hvn n - hv1‖) + ‖φ‖ * ‖vn n - v‖)
      have hpw_err : ∀ n (s : ℝ),
          ‖(∫ x, coulombForceIntegrand U j (φn n) (vn n) s x) -
            (∫ x, coulombForceIntegrand U j φ v s x)‖ ≤ err n := fun n s => by
        have Hφns := evolution_preserves_H hU (Hφn n) s
        have Hφs := evolution_preserves_H hU Hφ s
        have Hvns := evolution_preserves_H hU (Hvn n) s
        have Hvs := evolution_preserves_H hU Hv s
        have Hφd := hasCoulomb_sub Hφns Hφs
        have Hvd := hasCoulomb_sub Hvns Hvs
        choose w1 hw1 using inH2_to_inH1 (hasCoulomb_iff.mp Hvns).1
        choose w2 hw2 using inH2_to_inH1 (hasCoulomb_iff.mp Hvs).1
        have hwd : ∀ i, HasMomentum i (U s (vn n) - U s v) (w1 i - w2 i) :=
          fun i => hasMomentum_sub (hw1 i) (hw2 i)
        obtain ⟨hiA, hbA⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφd).1 hw1
        obtain ⟨hiB, hbB⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hwd
        obtain ⟨hi1, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφns).1 hw1
        obtain ⟨hi2, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hw2
        have hsp : (∫ x, coulombForceIntegrand U j (φn n) (vn n) s x) -
            (∫ x, coulombForceIntegrand U j φ v s x) =
            (∫ x, starRingEnd ℂ (((U s (φn n) - U s φ : L2Space) : Space3 → ℂ) x) *
              ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * ((U s (vn n) : Space3 → ℂ) x)) +
            (∫ x, starRingEnd ℂ ((U s φ : Space3 → ℂ) x) *
              ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * (((U s (vn n) - U s v : L2Space) : Space3 → ℂ) x)) := by
          refine ((integral_sub (f := coulombForceIntegrand U j (φn n) (vn n) s)
            (g := coulombForceIntegrand U j φ v s) hi1 hi2).symm).trans
            (Eq.trans ?_ (integral_add hiA hiB))
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (U s (φn n)) (U s φ),
            Lp.coeFn_sub (U s (vn n)) (U s v)] with x a b
          simp only [coulombForceIntegrand, Pi.sub_apply] at a b ⊢; rw [a, b, map_sub]; ring
        rw [hsp]
        refine (norm_add_le _ _).trans (add_le_add (hbA.trans ?_) (hbB.trans ?_))
        · have b1 := freeLap_le_coulomb Hφd
          rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map,
            LinearIsometryEquiv.norm_map] at b1
          have b1' : ‖U s (φn n) - U s φ‖ + ‖freeLap (U s (φn n) - U s φ)‖ ≤
              9 * ‖φn n - φ‖ + 2 * ‖hφn n - hφ1‖ := by
            rw [← map_sub, LinearIsometryEquiv.norm_map]; linarith
          have b2 : Real.sqrt (∑ i : Fin 3, ‖w1 i‖ ^ 2) ≤ Real.sqrt (‖vn n‖ * ‖hvn n‖) :=
            Real.sqrt_le_sqrt ((hasCoulomb_mom_sq_le Hvns hw1).trans
              (((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans_eq
                (by simp)))
          have b3 : ‖U s (φn n) - U s φ‖ * ‖U s (vn n)‖ = ‖φn n - φ‖ * ‖vn n‖ := by
            rw [← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          rw [b3]; exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left b1' hfc0) b2
            (Real.sqrt_nonneg _) (by positivity)) le_rfl
        · have b1 := freeLap_le_coulomb Hφs
          simp only [LinearIsometryEquiv.norm_map] at b1
          have b1' : ‖U s φ‖ + ‖freeLap (U s φ)‖ ≤ 9 * ‖φ‖ + 2 * ‖hφ1‖ := by
            rw [LinearIsometryEquiv.norm_map]; linarith
          have b2 : Real.sqrt (∑ i : Fin 3, ‖w1 i - w2 i‖ ^ 2) ≤
              Real.sqrt (‖vn n - v‖ * ‖hvn n - hv1‖) :=
            Real.sqrt_le_sqrt ((hasCoulomb_mom_sq_le Hvd hwd).trans
              (((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans_eq
                (by rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map,
                  LinearIsometryEquiv.norm_map])))
          have b3 : ‖U s φ‖ * ‖U s (vn n) - U s v‖ = ‖φ‖ * ‖vn n - v‖ := by
            rw [← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          rw [b3]; exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left b1' hfc0) b2
            (Real.sqrt_nonneg _) (by positivity)) le_rfl
      have hle_int : ∀ n,
          ‖(∫ s in (0 : ℝ)..t, ∫ x, coulombForceIntegrand U j (φn n) (vn n) s x) -
            (∫ s in (0 : ℝ)..t, ∫ x, coulombForceIntegrand U j φ v s x)‖ ≤ |t| * err n := by
        intro n
        rw [← intervalIntegral.integral_sub
          ((force_integral_continuous hU j (hasCoulomb_iff.mp (Hφn n)).1 (hpvn n)).intervalIntegrable 0 t)
          ((force_integral_continuous hU j hφ hpv).intervalIntegrable 0 t)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := err n)
          fun s _ => hpw_err n s).trans_eq (by rw [sub_zero, mul_comm])
      have herr0 : Tendsto err atTop (𝓝 0) := by
        have z1 := tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto φ)
        have z2 := tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto hφ1)
        have z3 := tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto v)
        have z4 := tendsto_iff_norm_sub_tendsto_zero.mp (yosida_approx_tendsto hv1)
        have nv := (continuous_norm.tendsto v).comp (yosida_approx_tendsto v)
        have nhv := (continuous_norm.tendsto hv1).comp (yosida_approx_tendsto hv1)
        have z12 : Tendsto (fun n => 9 * ‖φn n - φ‖ + 2 * ‖hφn n - hφ1‖) atTop (𝓝 0) := by
          have h := (z1.const_mul 9).add (z2.const_mul 2)
          rw [mul_zero, mul_zero, add_zero] at h; exact h
        have t1 : Tendsto (fun n =>
            forceConst * (9 * ‖φn n - φ‖ + 2 * ‖hφn n - hφ1‖) * Real.sqrt (‖vn n‖ * ‖hvn n‖) +
              ‖φn n - φ‖ * ‖vn n‖) atTop (𝓝 0) := by
          have ha := (z12.const_mul forceConst).mul ((Real.continuous_sqrt.tendsto (‖v‖ * ‖hv1‖)).comp (nv.mul nhv))
          have hb := z1.mul nv
          have hab := ha.add hb
          rw [mul_zero, zero_mul, zero_mul, add_zero] at hab; exact hab
        have z34 : Tendsto (fun n => Real.sqrt (‖vn n - v‖ * ‖hvn n - hv1‖)) atTop (𝓝 0) := by
          have hp := z3.mul z4; rw [mul_zero] at hp
          have h0 := (Real.continuous_sqrt.tendsto 0).comp hp
          rwa [Real.sqrt_zero] at h0
        have t2 : Tendsto (fun n =>
            forceConst * (9 * ‖φ‖ + 2 * ‖hφ1‖) * Real.sqrt (‖vn n - v‖ * ‖hvn n - hv1‖) +
              ‖φ‖ * ‖vn n - v‖) atTop (𝓝 0) := by
          have ha := z34.const_mul (forceConst * (9 * ‖φ‖ + 2 * ‖hφ1‖))
          have hb := z3.const_mul ‖φ‖
          have hab := ha.add hb
          rw [mul_zero, mul_zero, add_zero] at hab; exact hab
        have htot := t1.add t2; rwa [add_zero] at htot
      refine squeeze_zero (fun _ => norm_nonneg _) hle_int ?_
      have hc := herr0.const_mul |t|; rwa [mul_zero] at hc
    exact tendsto_nhds_unique
      (hL.congr fun n => hD2 (Hφn n) (Hhφn n) (Hvn n) (Hhvn n) (hpvn n) (hwvnt n)) hR
  intro φ hφ
  have hcont := force_integral_continuous hU j hφ hpu
  refine ⟨fun s _ => ?_, hcont.intervalIntegrable 0 t, ?_⟩
  · have Hφs := evolution_preserves_H hU (hasCoulomb_iff.mpr ⟨hφ, rfl⟩) s
    obtain ⟨ws, hws, _⟩ := evolution_preserves_H1 hU hpu s
    exact (force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hws).1
  · have hin_eq : ⟪φ, (U t).symm (wt j) - pu j⟫ = ⟪U t φ, wt j⟫ - ⟪φ, pu j⟫ := by
      rw [inner_sub_right]
      congr 1
      rw [← (U t).inner_map_map φ ((U t).symm (wt j)), LinearIsometryEquiv.apply_symm_apply]
    rw [hin_eq]
    obtain ⟨ψ, hψu, hψw⟩ := schwartz_dense_H1 hpu
    choose wtn hwtn hwtn_bd using fun n =>
      evolution_preserves_H1 hU (fun i => hasMomentum_schwartz i (ψ n)) t
    have hwtn_lim : Tendsto (fun n => wtn n j) atTop (𝓝 (wt j)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd : ∀ n, ‖wtn n j - wt j‖ ≤
          Real.sqrt (2 * ∑ i : Fin 3,
            ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
            ‖(ψ n).toLp 2 volume - u‖ ^ 2) := fun n => by
        obtain ⟨wd, hwd, hwd_le⟩ := evolution_preserves_H1 hU
          (fun i => hasMomentum_sub (hasMomentum_schwartz i (ψ n)) (hpu i)) t
        have heq : wd j = wtn n j - wt j :=
          hasMomentum_unique (hwd j)
            (by rw [map_sub]; exact hasMomentum_sub (hwtn n j) (hwt j))
        have hjs : ‖wd j‖ ^ 2 ≤ ∑ i : Fin 3, ‖wd i‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 3 => ‖wd i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hsq := (heq ▸ hjs).trans hwd_le
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le <| Real.sqrt_le_sqrt hsq
      refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
      have hws : ∀ i : Fin 3, Tendsto (fun n =>
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2) atTop (𝓝 0) :=
        fun i => by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hψw i)).pow 2
      have hss : Tendsto (fun n => ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => hws i
      have hus : Tendsto (fun n => ‖(ψ n).toLp 2 volume - u‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hψu).pow 2
      have hrad : Tendsto (fun n => 2 * ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
          ‖(ψ n).toLp 2 volume - u‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hss.const_mul 2).add hus
      have hsq0 := (Real.continuous_sqrt.tendsto 0).comp hrad
      rwa [Real.sqrt_zero] at hsq0
    have hL : Tendsto
        (fun n => ⟪U t φ, wtn n j⟫ -
          ⟪φ, ((-Complex.I) • (∂_{stdBasis j} (ψ n))).toLp 2 volume⟫) atTop
        (𝓝 (⟪U t φ, wt j⟫ - ⟪φ, pu j⟫)) :=
      (tendsto_const_nhds.inner hwtn_lim).sub (tendsto_const_nhds.inner (hψw j))
    let k := freeLap φ + coulombPot φ
    have Hφ : HasCoulombHamiltonian φ k := hasCoulomb_iff.mpr ⟨hφ, rfl⟩
    have hfc0 : 0 ≤ forceConst := mul_nonneg (mul_nonneg two_pos.le sobolevConst_nonneg)
      (Real.sqrt_nonneg _)
    have hR : Tendsto
        (fun n => ∫ s in (0 : ℝ)..t,
          ∫ x, coulombForceIntegrand U j φ ((ψ n).toLp 2 volume) s x) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, ∫ x, coulombForceIntegrand U j φ u s x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let err : ℕ → ℝ := fun n =>
        forceConst * (9 * ‖φ‖ + 2 * ‖k‖) *
          Real.sqrt (2 * ∑ i : Fin 3,
            ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
            ‖(ψ n).toLp 2 volume - u‖ ^ 2) +
        ‖φ‖ * ‖(ψ n).toLp 2 volume - u‖
      have hle : ∀ n,
          ‖(∫ s in (0 : ℝ)..t, ∫ x, coulombForceIntegrand U j φ ((ψ n).toLp 2 volume) s x) -
            (∫ s in (0 : ℝ)..t, ∫ x, coulombForceIntegrand U j φ u s x)‖ ≤ |t| * err n := by
        intro n
        rw [← intervalIntegral.integral_sub
          ((force_integral_continuous hU j hφ
            (fun i => hasMomentum_schwartz i (ψ n))).intervalIntegrable 0 t)
          (hcont.intervalIntegrable 0 t)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := err n) fun s _ => ?_).trans_eq
          (by rw [sub_zero, mul_comm])
        have Hφs := evolution_preserves_H hU Hφ s
        obtain ⟨wds, hwds, hwds_le⟩ := evolution_preserves_H1 hU
          (fun i => hasMomentum_sub (hasMomentum_schwartz i (ψ n)) (hpu i)) s
        obtain ⟨w1, hw1, _⟩ := evolution_preserves_H1 hU
          (fun i => hasMomentum_schwartz i (ψ n)) s
        obtain ⟨w2, hw2, _⟩ := evolution_preserves_H1 hU hpu s
        obtain ⟨hi1, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hw1
        obtain ⟨hi2, _⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hw2
        obtain ⟨_, hbd⟩ := force_pair_integrable_and_bound j (hasCoulomb_iff.mp Hφs).1 hwds
        have hsub : (∫ x, coulombForceIntegrand U j φ ((ψ n).toLp 2 volume) s x) -
            (∫ x, coulombForceIntegrand U j φ u s x) =
            ∫ x, starRingEnd ℂ ((U s φ : Space3 → ℂ) x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) *
              ((U s ((ψ n).toLp 2 volume - u) : Space3 → ℂ) x) := by
          rw [← integral_sub (f := coulombForceIntegrand U j φ ((ψ n).toLp 2 volume) s)
            (g := coulombForceIntegrand U j φ u s) hi1 hi2]
          refine integral_congr_ae ?_
          rw [map_sub]
          filter_upwards [Lp.coeFn_sub (U s ((ψ n).toLp 2 volume)) (U s u)] with x hx
          simp only [coulombForceIntegrand, Pi.sub_apply] at hx ⊢; rw [hx]; ring
        have hfl_b : ‖U s φ‖ + ‖freeLap (U s φ)‖ ≤ 9 * ‖φ‖ + 2 * ‖k‖ := by
          have := freeLap_le_coulomb Hφs; simp only [LinearIsometryEquiv.norm_map] at this ⊢; linarith
        rw [hsub]
        refine hbd.trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
            (by simpa only [LinearIsometryEquiv.norm_map] using hfl_b) hfc0)
          (Real.sqrt_le_sqrt hwds_le) (Real.sqrt_nonneg _) (by positivity))
          (by rw [LinearIsometryEquiv.norm_map])
      refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
      have zu := tendsto_iff_norm_sub_tendsto_zero.mp hψu
      have zw : ∀ i : Fin 3, Tendsto (fun n =>
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2) atTop (𝓝 0) :=
        fun i => by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hψw i)).pow 2
      have zss : Tendsto (fun n => ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => zw i
      have zu2 : Tendsto (fun n => ‖(ψ n).toLp 2 volume - u‖ ^ 2) atTop (𝓝 0) := by
        simpa using zu.pow 2
      have zrad : Tendsto (fun n => 2 * ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
          ‖(ψ n).toLp 2 volume - u‖ ^ 2) atTop (𝓝 0) := by
        simpa using (zss.const_mul 2).add zu2
      have zsq : Tendsto (fun n => Real.sqrt (2 * ∑ i : Fin 3,
          ‖((-Complex.I) • (∂_{stdBasis i} (ψ n))).toLp 2 volume - pu i‖ ^ 2 +
          ‖(ψ n).toLp 2 volume - u‖ ^ 2)) atTop (𝓝 0) := by
        have h0 := (Real.continuous_sqrt.tendsto 0).comp zrad
        rwa [Real.sqrt_zero] at h0
      have herr0 : Tendsto err atTop (𝓝 0) := by
        simpa [err] using (tendsto_const_nhds.mul zsq).add (tendsto_const_nhds.mul zu)
      simpa using herr0.const_mul |t|
    exact tendsto_nhds_unique
      (hL.congr fun n => hH2 hφ (schwartz_inH2 (ψ n))
        (fun i => hasMomentum_schwartz i (ψ n)) (hwtn n)) hR

private lemma force_integral_unique {U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space}
    {t : ℝ} {j : Fin 3} {u q₁ q₂ : L2Space}
    (h1 : HasCoulombForceIntegral U t j u q₁)
    (h2 : HasCoulombForceIntegral U t j u q₂) : q₁ = q₂ := by
  refine sub_eq_zero.mp (eq_of_schwartz_inner_zero fun φ => ?_)
  rw [inner_sub_right, (h1 _ (schwartz_inH2 φ)).2.2, (h2 _ (schwartz_inH2 φ)).2.2, sub_self]

private lemma fin3_minkowski (a b : Fin 3 → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    Real.sqrt (∑ j : Fin 3, (a j + b j) ^ 2) ≤
      Real.sqrt (∑ j : Fin 3, a j ^ 2) + Real.sqrt (∑ j : Fin 3, b j ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : (∑ j : Fin 3, a j * b j) ^ 2 ≤
      (∑ j : Fin 3, a j ^ 2) * (∑ j : Fin 3, b j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hcs' : ∑ j : Fin 3, a j * b j ≤
      Real.sqrt (∑ j : Fin 3, a j ^ 2) * Real.sqrt (∑ j : Fin 3, b j ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j : Fin 3, (a j + b j) ^ 2 =
      (∑ j : Fin 3, a j ^ 2) + 2 * (∑ j : Fin 3, a j * b j) + (∑ j : Fin 3, b j ^ 2) := by
    simp only [Fin.sum_univ_three]; ring
  have hsq : (Real.sqrt (∑ j : Fin 3, a j ^ 2) + Real.sqrt (∑ j : Fin 3, b j ^ 2)) ^ 2 =
      (∑ j : Fin 3, a j ^ 2) +
        2 * (Real.sqrt (∑ j : Fin 3, a j ^ 2) * Real.sqrt (∑ j : Fin 3, b j ^ 2)) +
        (∑ j : Fin 3, b j ^ 2) := by
    rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
  have _ := ha; have _ := hb
  linarith

theorem main_proof :
    (∃ U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space, IsCoulombEvolution U) ∧
    ∀ (U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space), IsCoulombEvolution U →
      ∀ t : ℝ, IsRelativelyMomentumBounded U t := by
  refine ⟨exists_coulombEvolution, fun U hU t => ⟨?_, ?_⟩⟩
  · intro u hu j
    choose pu hpu using hu
    obtain ⟨wt, hwt, _⟩ := evolution_preserves_H1 hU hpu t
    exact ⟨(U t).symm (wt j) - pu j, duhamel_momentum hU t j hpu hwt⟩
  · refine ⟨1 + Real.sqrt 2, 1, by positivity, zero_le_one, fun u pu q hpu hq => ?_⟩
    obtain ⟨wt, hwt, hwt_le⟩ := evolution_preserves_H1 hU hpu t
    have hq_eq : ∀ j, q j = (U t).symm (wt j) - pu j := fun j =>
      force_integral_unique (hq j) (duhamel_momentum hU t j hpu hwt)
    have hq_le : Real.sqrt (∑ j : Fin 3, ‖q j‖ ^ 2) ≤
        Real.sqrt (∑ j : Fin 3, ‖wt j‖ ^ 2) + Real.sqrt (∑ j : Fin 3, ‖pu j‖ ^ 2) := by
      have h1 : Real.sqrt (∑ j : Fin 3, ‖q j‖ ^ 2) ≤
          Real.sqrt (∑ j : Fin 3, (‖wt j‖ + ‖pu j‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => by
          rw [hq_eq j]
          have hsub : ‖(U t).symm (wt j) - pu j‖ ≤ ‖wt j‖ + ‖pu j‖ :=
            (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
          exact sq_le_sq' (by linarith [norm_nonneg ((U t).symm (wt j) - pu j)]) hsub)
      exact h1.trans (fin3_minkowski (fun j => ‖wt j‖) (fun j => ‖pu j‖)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    set P := Real.sqrt (∑ j : Fin 3, ‖pu j‖ ^ 2)
    have hP0 : 0 ≤ P := Real.sqrt_nonneg _
    have hP2 : P ^ 2 = ∑ j : Fin 3, ‖pu j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hwt_sqrt : Real.sqrt (∑ j : Fin 3, ‖wt j‖ ^ 2) ≤ Real.sqrt 2 * P + ‖u‖ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hexp : (Real.sqrt 2 * P + ‖u‖) ^ 2 =
          2 * P ^ 2 + 2 * Real.sqrt 2 * P * ‖u‖ + ‖u‖ ^ 2 := by
        rw [add_sq, mul_pow, Real.sq_sqrt two_pos.le]; ring
      have hnn : 0 ≤ 2 * Real.sqrt 2 * P * ‖u‖ := by positivity
      linarith
    linarith

end MO487077

theorem OMA.solution : type_of% @OMA.S_mo_487077.main :=
  MO487077.main_proof
