import OMAStatements.S_mo_480715
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Disproof of MathOverflow 480715

We prove a general rigidity theorem refuting the existence of spatially non-constant generalized
convolution-semigroup kernels `ρ_k` (`k ≥ 2`) on every connected compact topological group `G`
equipped with its probability Haar measure `μ`: if `ρ_k : G → ℝ → ℝ` is spatially continuous and
satisfies the `2k`-fold convolution identity for some `φ_k : (0, ∞) → (0, ∞)`, then at `k = 2`
(substituting `g₁ = x₁, g₂ = x₁⁻¹ a, g₃ = x₂, g₄ = x₂⁻¹ a` and setting `ψ_a(y) = f(y) f(y⁻¹ a)`
for `f = ρ_2(·, t)`), comparing `(x₁, x₂) = (1, 1)` with the `μ × μ`-average yields
`∫_G (ψ_a(h) - ∫ ψ_a)² dμ(h) = 0`, so `f(y) f(y⁻¹ a) = f(1) f(a)` for all `a, y ∈ G`. Whenever
`f` is not identically zero, `χ(y) = f(y) / f(1)` is a continuous homomorphism `G → ℝˣ`, hence
takes values in `{-1, 1}` by compactness and is identically `1` by connectedness, forcing `f` to
be constant for every `t > 0`.

Instantiating with the nontrivial connected compact matrix Lie group `G = SO(2) ≤ GL_2(ℝ)`, its
normalized Haar measure `μ`, and its exact smooth Riemannian heat kernel
`ρ(R(θ), t) = 1 + 2 ∑_{m ≥ 1} e^{-m² t} cos(m θ)` (extended smoothly to
`{A ∈ Mat_{2×2}(ℝ) : A_{00}² + A_{10}² < 2} × (0, ∞)` via holomorphic uniform convergence) at
`k = 2` disproves `OMA.S_mo_480715.main`.
-/

namespace MO480715

open MeasureTheory Filter Topology Set OMA.S_mo_480715
open scoped Matrix.Norms.Elementwise NNReal ENNReal

noncomputable section

/-! ### Universal rigidity for `k = 2` on any connected compact topological group -/

private lemma tendsto_intervalIntegral_of_unif {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfc : ∀ N, ContinuousOn (f N) (uIcc a b))
    (hu : TendstoUniformlyOn f g atTop (uIcc a b)) :
    Tendsto (fun N => ∫ θ in a..b, f N θ) atTop (𝓝 (∫ θ in a..b, g θ)) := by
  have hgc : ContinuousOn g (uIcc a b) := hu.continuousOn (Eventually.of_forall hfc).frequently
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < ε / (b - a + 1) := div_pos hε (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hu) (ε / (b - a + 1)) hpos)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hfc N).intervalIntegrable)
    hgc.intervalIntegrable]
  have hle : ‖∫ θ in a..b, (f N θ - g θ)‖ ≤ (ε / (b - a + 1)) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => by
      have hm : θ ∈ uIcc a b := uIoc_subset_uIcc hθ
      have hd := hN₀ N hN θ hm
      rw [dist_eq_norm, norm_sub_rev] at hd
      exact hd.le
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  have hlt : (ε / (b - a + 1)) * (b - a) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    linarith
  exact lt_of_le_of_lt hle hlt

private theorem k2_constant_of_connected {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] [ConnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [hhaar : μ.IsHaarMeasure] [hprob : IsProbabilityMeasure μ]
    {f F : G → ℝ} (hf : Continuous f)
    (hconv : ∀ g₁ g₂ g₃ g₄ : G,
      (∫ h : G, (f (g₁ * h) * f (h⁻¹ * g₂)) * (f (g₃ * h) * f (h⁻¹ * g₄)) ∂μ) =
        F (g₁ * g₂ * g₃ * g₄)) :
    ∀ g : G, f g = f 1 := by
  let ψ : G → G → ℝ := fun a y => f y * f (y⁻¹ * a)
  have hψc : ∀ a : G, Continuous (ψ a) := fun a =>
    hf.mul (hf.comp (continuous_inv.mul continuous_const))
  let c : G → ℝ := fun a => ∫ y : G, ψ a y ∂μ
  have hpair : ∀ a x₁ x₂ : G,
      (∫ h : G, ψ a (x₁ * h) * ψ a (x₂ * h) ∂μ) = F (a * a) := fun a x₁ x₂ => by
    have h := hconv x₁ (x₁⁻¹ * a) x₂ (x₂⁻¹ * a)
    have hprod : x₁ * (x₁⁻¹ * a) * (x₂ * (x₂⁻¹ * a)) = a * a := by group
    have hmul : x₁ * (x₁⁻¹ * a) * x₂ * (x₂⁻¹ * a) = a * a := by group
    rw [hmul] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun h0 => ?_)
    have e1 : h0⁻¹ * (x₁⁻¹ * a) = (x₁ * h0)⁻¹ * a := by group
    have e2 : h0⁻¹ * (x₂⁻¹ * a) = (x₂ * h0)⁻¹ * a := by group
    dsimp only [ψ]; rw [e1, e2]
  have hshift : ∀ a h : G, (∫ x : G, ψ a (x * h) ∂μ) = c a := fun a h => by
    let ν : Measure G := Measure.map (fun x : G => x * h) μ
    have hmc : Continuous (fun x : G => x * h) := continuous_id.mul continuous_const
    have : ν.IsMulLeftInvariant :=
      ⟨fun g => by
        rw [Measure.map_map (continuous_const_mul g).measurable hmc.measurable]
        have hcomp : ((fun x : G => g * x) ∘ fun x : G => x * h) =
            (fun x : G => x * h) ∘ fun x : G => g * x :=
          funext fun x => (mul_assoc g x h).symm
        rw [hcomp, ← Measure.map_map hmc.measurable (continuous_const_mul g).measurable,
          map_mul_left_eq_self]⟩
    have hν1 : ν univ = 1 := by
      rw [Measure.map_apply hmc.measurable MeasurableSet.univ, preimage_univ, measure_univ]
    have : IsProbabilityMeasure ν := ⟨hν1⟩
    have : ν.IsHaarMeasure :=
      Measure.isHaarMeasure_of_isCompact_nonempty_interior ν (univ : Set G) isCompact_univ
        ⟨1, by rw [interior_univ]; exact mem_univ 1⟩ (by simp [hν1]) (by simp [hν1])
    have hsm : ν = Measure.haarScalarFactor ν μ • μ := Measure.isMulLeftInvariant_eq_smul ν μ
    have hs1 : Measure.haarScalarFactor ν μ = 1 := by
      have hu := congr_arg (fun m : Measure G => (m univ).toReal) hsm
      simp only [Measure.smul_apply, measure_univ, hν1, ENNReal.toReal_one,
        ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_toReal] at hu
      exact NNReal.eq hu.symm
    have hνeq : ν = μ := by rw [hsm, hs1, one_smul]
    have hi : (∫ y : G, ψ a y ∂ν) = ∫ x : G, ψ a (x * h) ∂μ :=
      integral_map hmc.aemeasurable (hψc a).aestronglyMeasurable
    rw [← hi, hνeq]
  have hF_sq : ∀ a : G, F (a * a) = (c a) ^ 2 := fun a => by
    have h1 : (∫ x₁ : G, (∫ x₂ : G, (∫ h : G, ψ a (x₁ * h) * ψ a (x₂ * h) ∂μ) ∂μ) ∂μ) =
        F (a * a) := by
      simp_rw [hpair a, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_smul]
    rw [← h1]
    have hcont3 : ∀ x₁ : G, Continuous (fun p : G × G => ψ a (x₁ * p.1) * ψ a (p.2 * p.1)) :=
      fun x₁ => ((hψc a).comp (continuous_const.mul continuous_fst)).mul
        ((hψc a).comp (continuous_snd.mul continuous_fst))
    have hswap1 : ∀ x₁ : G,
        (∫ x₂ : G, ∫ h : G, ψ a (x₁ * h) * ψ a (x₂ * h) ∂μ ∂μ) =
          c a * ∫ h : G, ψ a (x₁ * h) ∂μ := fun x₁ => by
      have hi : Integrable (fun p : G × G => ψ a (x₁ * p.2) * ψ a (p.1 * p.2)) (μ.prod μ) := by
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hψc a).continuousOn
        refine (integrable_const (max M 0 * max M 0)).mono'
          (((hψc a).comp (continuous_const.mul continuous_snd)).mul
            ((hψc a).comp (continuous_fst.mul continuous_snd))).aestronglyMeasurable
          (.of_forall fun p => by
            rw [norm_mul]
            exact mul_le_mul ((hM _ (mem_univ _)).trans (le_max_left M 0))
              ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _) (le_max_right M 0))
      rw [integral_integral_swap hi]
      have hstep : ∀ h : G, (∫ x₂ : G, ψ a (x₁ * h) * ψ a (x₂ * h) ∂μ) =
          ψ a (x₁ * h) * c a := fun h => by
        rw [integral_const_mul, hshift a h]
      simp_rw [hstep]
      rw [integral_mul_const, mul_comm]
    simp_rw [hswap1]
    rw [integral_const_mul]
    have hi2 : Integrable (fun p : G × G => ψ a (p.1 * p.2)) (μ.prod μ) := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hψc a).continuousOn
      exact (integrable_const (max M 0)).mono'
        ((hψc a).comp (continuous_fst.mul continuous_snd)).aestronglyMeasurable
        (.of_forall fun p => (hM _ (mem_univ _)).trans (le_max_left M 0))
    rw [integral_integral_swap hi2]
    simp_rw [hshift a]
    simp [sq]
  have hψ_const : ∀ a y : G, ψ a y = c a := fun a y => by
    have hsq_int : (∫ h : G, (ψ a h) ^ 2 ∂μ) = (c a) ^ 2 := by
      have h0 : (∫ h : G, (ψ a h) ^ 2 ∂μ) = F (a * a) := by
        refine (integral_congr_ae (.of_forall fun h => ?_)).trans (hpair a 1 1)
        simp only [one_mul, sq]
      exact h0.trans (hF_sq a)
    have hpi : Integrable (ψ a) μ := (hψc a).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (ψ a))
    have hp2i : Integrable (fun h : G => (ψ a h) ^ 2) μ :=
      ((hψc a).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hvar : (∫ h : G, (ψ a h - c a) ^ 2 ∂μ) = 0 := by
      have hexp : (fun h : G => (ψ a h - c a) ^ 2) =
          fun h : G => (ψ a h) ^ 2 + (-(2 * c a) * ψ a h + (c a) ^ 2) := by ext h; ring
      have htail : Integrable (fun h : G => -(2 * c a) * ψ a h + (c a) ^ 2) μ :=
        (hpi.const_mul _).add (integrable_const _)
      rw [hexp, integral_add hp2i htail,
        integral_add (hpi.const_mul _) (integrable_const _), integral_const_mul, hsq_int,
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      change (c a) ^ 2 + (-(2 * c a) * c a + (c a) ^ 2) = 0
      ring
    have hgc : Continuous (fun h : G => (ψ a h - c a) ^ 2) :=
      ((hψc a).sub continuous_const).pow 2
    have hzero : (ψ a y - c a) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < (ψ a y - c a) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      let V : Set G := {h : G | (ψ a y - c a) ^ 2 / 2 < (ψ a h - c a) ^ 2}
      have hVo : IsOpen V := isOpen_lt continuous_const hgc
      have hyV : y ∈ V := half_lt_self hpos
      have hμV : 0 < μ V := hVo.measure_pos μ ⟨y, hyV⟩
      have hμV_fin : μ V ≠ ⊤ := measure_ne_top μ V
      have hle : ((ψ a y - c a) ^ 2 / 2) * (μ V).toReal ≤
          ∫ h : G, (ψ a h - c a) ^ 2 ∂μ := by
        calc ((ψ a y - c a) ^ 2 / 2) * (μ V).toReal
            = ∫ _ in V, (ψ a y - c a) ^ 2 / 2 ∂μ := by
                rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ ∫ h in V, (ψ a h - c a) ^ 2 ∂μ :=
              setIntegral_mono_on (integrableOn_const hμV_fin)
                (hgc.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn
                hVo.measurableSet fun h hh => le_of_lt hh
          _ ≤ ∫ h : G, (ψ a h - c a) ^ 2 ∂μ :=
              setIntegral_le_integral
                (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (.of_forall fun _ => sq_nonneg _)
      have hpos2 : 0 < ((ψ a y - c a) ^ 2 / 2) * (μ V).toReal :=
        mul_pos (half_pos hpos) (ENNReal.toReal_pos hμV.ne' hμV_fin)
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hmul_id : ∀ y z : G, f y * f z = f 1 * f (y * z) := fun y z => by
    have h1 := hψ_const (y * z) y
    have h2 := hψ_const (y * z) 1
    dsimp only [ψ] at h1 h2
    rw [inv_mul_cancel_left] at h1
    rw [inv_one, one_mul] at h2
    exact h1.trans h2.symm
  by_cases hf1 : f 1 = 0
  · intro g
    have h := hmul_id g g
    rw [hf1, zero_mul] at h
    exact (mul_self_eq_zero.mp h).trans hf1.symm
  · let χ : G → ℝ := fun g => f g / f 1
    have hχc : Continuous χ := hf.div_const (f 1)
    have hχ1 : χ 1 = 1 := div_self hf1
    have hχ_mul : ∀ y z : G, χ (y * z) = χ y * χ z := fun y z => by
      dsimp only [χ]
      have h := hmul_id y z
      field_simp [hf1]
      linarith
    have hχ_pow : ∀ (g : G) (m : ℕ), χ (g ^ m) = (χ g) ^ m := fun g m => by
      induction m with
      | zero => simp [hχ1]
      | succ m ih => rw [pow_succ, hχ_mul, ih, pow_succ]
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hχc.continuousOn
    have habs_le : ∀ g : G, |χ g| ≤ 1 := fun g => by
      by_contra hgt
      have h1 : 1 < |χ g| := not_le.mp hgt
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max M 0) h1
      have hle : |χ g| ^ m ≤ max M 0 := by
        rw [← abs_pow, ← hχ_pow g m, ← Real.norm_eq_abs]
        exact (hM (g ^ m) (mem_univ _)).trans (le_max_left M 0)
      linarith
    have hχ_pm : ∀ g : G, χ g = 1 ∨ χ g = -1 := fun g => by
      have hprod : |χ g| * |χ g⁻¹| = 1 := by
        rw [← abs_mul, ← hχ_mul, mul_inv_cancel, hχ1, abs_one]
      have h1 : |χ g| ≤ 1 := habs_le g
      have h2 : |χ g⁻¹| ≤ 1 := habs_le g⁻¹
      have hnn : 0 ≤ |χ g| := abs_nonneg _
      have heq1 : |χ g| = 1 := le_antisymm h1 (by nlinarith)
      exact eq_or_eq_neg_of_abs_eq heq1
    have hclopen : IsClopen {g : G | χ g = 1} := by
      refine ⟨isClosed_eq hχc continuous_const, ?_⟩
      have heq : {g : G | χ g = 1} = {g : G | (0 : ℝ) < χ g} := by
        ext g
        change χ g = 1 ↔ (0 : ℝ) < χ g
        rcases hχ_pm g with h | h <;> rw [h] <;> norm_num
      rw [heq]; exact isOpen_lt continuous_const hχc
    have huniv : {g : G | χ g = 1} = univ :=
      (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, hχ1⟩)
    intro g
    have hg1 : χ g = 1 := by
      have : g ∈ ({x : G | χ x = 1} : Set G) := huniv ▸ mem_univ g
      exact this
    exact (div_eq_one_iff_eq hf1).mp hg1

/-! ### Explicit witness: `SO(2) ≤ GL_2(ℝ)` and its exact smooth Riemannian heat kernel -/

private def rotMat (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z.1).re, -(z.1).im; (z.1).im, (z.1).re]

private lemma rotMat_normSq (z : Circle) : (z.1).re ^ 2 + (z.1).im ^ 2 = 1 := by
  rw [← sq_eq_one_iff.mpr (Or.inl (Circle.norm_coe z)), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]; ring

private lemma rotMat_one : rotMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]

private lemma rotMat_mul (z w : Circle) : rotMat (z * w) = rotMat z * rotMat w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

private def rotGL : Circle →* Matrix.GeneralLinearGroup (Fin 2) ℝ where
  toFun z :=
    { val := rotMat z
      inv := rotMat z⁻¹
      val_inv := by rw [← rotMat_mul, mul_inv_cancel, rotMat_one]
      inv_val := by rw [← rotMat_mul, inv_mul_cancel, rotMat_one] }
  map_one' := by ext i j; simp [rotMat_one]
  map_mul' z w := by ext i j; simp [rotMat_mul]

private lemma rotGL_injective : Function.Injective rotGL := by
  intro z w h
  have h00 : (rotMat z) 0 0 = (rotMat w) 0 0 := congr_arg (fun g => g.val 0 0) h
  have h10 : (rotMat z) 1 0 = (rotMat w) 1 0 := congr_arg (fun g => g.val 1 0) h
  apply Subtype.ext; apply Complex.ext
  · simpa [rotMat] using h00
  · simpa [rotMat] using h10

private lemma rotGL_continuous : Continuous rotGL := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact (Complex.continuous_im.comp continuous_subtype_val).neg
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact Complex.continuous_re.comp continuous_subtype_val
  · have hinv : Continuous (fun z : Circle => (z⁻¹ : Circle).1) :=
      (continuous_star.comp continuous_subtype_val).congr fun z => (Circle.coe_inv_eq_conj z).symm
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_re.comp hinv
    · exact (Complex.continuous_im.comp hinv).neg
    · exact Complex.continuous_im.comp hinv
    · exact Complex.continuous_re.comp hinv

private def so2Sub : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) := rotGL.range

private lemma so2_isCompact : IsCompact (so2Sub : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)) := by
  change IsCompact (Set.range rotGL)
  exact isCompact_range rotGL_continuous

private lemma so2_isClosed : IsClosed (so2Sub : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)) :=
  so2_isCompact.isClosed

private def circleToSO2 : Circle ≃ₜ so2Sub :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective rotGL.rangeRestrict
      ⟨fun _ _ h => rotGL_injective (congr_arg Subtype.val h), rotGL.rangeRestrict_surjective⟩)
    (rotGL_continuous.subtype_mk _))

private lemma circleToSO2_mul (z w : Circle) :
    circleToSO2 (z * w) = circleToSO2 z * circleToSO2 w := by
  apply Subtype.ext; exact rotGL.map_mul z w

private lemma so2_compactSpace : CompactSpace so2Sub :=
  circleToSO2.compactSpace

private lemma so2_connectedSpace : ConnectedSpace so2Sub := by
  have hconn : IsConnected ((fun θ : ℝ => Circle.exp θ) '' univ) :=
    isConnected_univ.image (fun θ : ℝ => Circle.exp θ)
      (map_continuous Circle.exp).continuousOn
  have hsurj : (fun θ : ℝ => Circle.exp θ) '' univ = (univ : Set Circle) := by
    rw [image_univ]
    ext z; simp only [mem_range, mem_univ, iff_true]
    refine ⟨Complex.arg z.1, Subtype.ext ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z.1
    rw [Circle.norm_coe z, Complex.ofReal_one, one_mul] at h
    rw [Circle.coe_exp]
    exact h
  rw [hsurj] at hconn
  have : ConnectedSpace Circle := connectedSpace_iff_univ.mpr hconn
  have himg : IsConnected (circleToSO2 '' (univ : Set Circle)) :=
    isConnected_univ.image circleToSO2 circleToSO2.continuous.continuousOn
  rw [image_univ, circleToSO2.surjective.range_eq] at himg
  exact connectedSpace_iff_univ.mpr himg

private lemma so2_nontrivial : Nontrivial so2Sub :=
  ⟨⟨circleToSO2 1, circleToSO2 (-1), fun h => by
    have h1 : (1 : Circle) = -1 := circleToSO2.injective h
    have h2 : (1 : ℝ) = -1 := by simpa using congr_arg (fun z : Circle => z.1.re) h1
    norm_num at h2⟩⟩

/-! ### Smooth heat kernel on `SO(2)` -/

private def so2OpenSet : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {A | A 0 0 ^ 2 + A 1 0 ^ 2 < 2}

private def holoTheta (q : ℂ) (w : ℂ) : ℂ :=
  ∑' m : ℕ, Complex.exp (-(((m + 1 : ℕ) : ℂ) ^ 2) * w) * q ^ (m + 1)

private def wThetaTerm (P : ℕ → ℂ) (s m : ℕ) (p : ℂ × ℂ) : ℂ :=
  P m * Complex.exp (-(((m + 1 : ℕ) : ℂ) ^ 2) * p.2) *
    (if s ≤ m + 1 then p.1 ^ (m + 1 - s) else 0)

private def wTheta (P : ℕ → ℂ) (s : ℕ) (p : ℂ × ℂ) : ℂ :=
  ∑' m : ℕ, wThetaTerm P s m p

private lemma wTheta_majorant_summable (C : ℝ) (hC : 0 ≤ C) (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable (fun m : ℕ =>
      C * ((m + 1 : ℕ) : ℝ) ^ d * Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * r) *
        (2 : ℝ) ^ (m + 1)) := by
  have hbd : ∀ᶠ m : ℕ in atTop,
      C * ((m + 1 : ℕ) : ℝ) ^ d * Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * r) *
        (2 : ℝ) ^ (m + 1) ≤ C * (Real.exp (-1)) ^ (m + 1) := by
    obtain ⟨M, hM⟩ := exists_nat_ge (((d : ℝ) + 2) / r)
    refine eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
    set k : ℝ := ((m + 1 : ℕ) : ℝ)
    have hk_ge : ((d : ℝ) + 2) / r ≤ k :=
      hM.trans (show (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ_of_le hm)
    have hkr : (d : ℝ) + 2 ≤ k * r := (div_le_iff₀ hr).mp hk_ge
    have hk_pos : 0 < k := by positivity
    have hkd : k ^ d ≤ Real.exp ((d : ℝ) * k) := by
      have h1 : k ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
      exact (pow_le_pow_left₀ hk_pos.le h1 d).trans_eq (by rw [← Real.exp_nat_mul])
    have h2k : (2 : ℝ) ^ (m + 1) ≤ Real.exp k := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (pow_le_pow_left₀ (by norm_num) h2 (m + 1)).trans_eq (by
        rw [← Real.exp_nat_mul, mul_one])
    have hprod : k ^ d * Real.exp (-(k ^ 2) * r) * (2 : ℝ) ^ (m + 1) ≤
        Real.exp ((d : ℝ) * k + (-(k ^ 2) * r) + k) := by
      have ha := mul_le_mul (mul_le_mul_of_nonneg_right hkd (Real.exp_pos (-(k ^ 2) * r)).le) h2k
        (by positivity) (by positivity)
      exact ha.trans_eq (by rw [← Real.exp_add, ← Real.exp_add])
    have hexp_le : Real.exp ((d : ℝ) * k + (-(k ^ 2) * r) + k) ≤ (Real.exp (-1)) ^ (m + 1) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hstep := mul_le_mul_of_nonneg_left (hprod.trans hexp_le) hC
    simpa only [mul_assoc] using hstep
  exact Summable.of_norm_bounded_eventually_nat
    ((((summable_geometric_of_lt_one (r := Real.exp (-1)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).comp_injective Nat.succ_injective).congr
      fun _ => rfl).mul_left C)
    (hbd.mono fun m hm => by rwa [Real.norm_of_nonneg (by positivity)])

private lemma wThetaTerm_norm_le {P : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) {d : ℕ}
    (hP : ∀ m : ℕ, ‖P m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ d) (s m : ℕ) {r : ℝ} {p : ℂ × ℂ}
    (hp1 : ‖p.1‖ < 2) (hp2 : r < p.2.re) :
    ‖wThetaTerm P s m p‖ ≤
      C * ((m + 1 : ℕ) : ℝ) ^ d * Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * r) *
        (2 : ℝ) ^ (m + 1) := by
  unfold wThetaTerm
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hexp : Real.exp (-(((m + 1 : ℕ) : ℂ) ^ 2) * p.2).re ≤
      Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * r) := by
    have hc : (-(((m + 1 : ℕ) : ℂ) ^ 2)) = ((-(((m + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.re_ofReal_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp2.le (neg_nonpos.mpr (sq_nonneg _)))
  have hpow : ‖if s ≤ m + 1 then p.1 ^ (m + 1 - s) else (0 : ℂ)‖ ≤ (2 : ℝ) ^ (m + 1) := by
    split_ifs
    · rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hp1.le _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    · rw [norm_zero]; positivity
  exact mul_le_mul (mul_le_mul (hP m) hexp (Real.exp_pos _).le (by positivity)) hpow
    (norm_nonneg _) (by positivity)

private lemma wThetaTerm_hasFDerivAt (P : ℕ → ℂ) (s m : ℕ) (p : ℂ × ℂ) :
    HasFDerivAt (wThetaTerm P s m)
      (wThetaTerm (fun j => -(((j + 1 : ℕ) : ℂ) ^ 2) * P j) s m p •
          ContinuousLinearMap.snd ℂ ℂ ℂ +
        wThetaTerm (fun j => ((j + 1 - s : ℕ) : ℂ) * P j) (s + 1) m p •
          ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
  have ha : HasFDerivAt (fun q : ℂ × ℂ => -(((m + 1 : ℕ) : ℂ) ^ 2) * q.2)
      ((-(((m + 1 : ℕ) : ℂ) ^ 2)) • ContinuousLinearMap.snd ℂ ℂ ℂ) p :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.const_mul (-(((m + 1 : ℕ) : ℂ) ^ 2))
  have h1 := ((Complex.hasDerivAt_exp
    (-(((m + 1 : ℕ) : ℂ) ^ 2) * p.2)).comp_hasFDerivAt p ha).const_mul (P m)
  by_cases hs : s + 1 ≤ m + 1
  · have hs0 : s ≤ m + 1 := Nat.le_of_succ_le hs
    have h2 := (hasDerivAt_pow (m + 1 - s) p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have hfun : wThetaTerm P s m = fun q : ℂ × ℂ =>
        (P m * Complex.exp (-(((m + 1 : ℕ) : ℂ) ^ 2) * q.2)) * q.1 ^ (m + 1 - s) := by
      ext q; simp [wThetaTerm, hs0]
    rw [hfun]
    refine (h1.mul h2).congr_fderiv ?_
    have hsub' : m + 1 - s - 1 = m + 1 - (s + 1) := by omega
    ext <;> (simp [wThetaTerm, hs, hs0, hsub']; try ring)
  · by_cases hs0 : s ≤ m + 1
    · have heq : m + 1 - s = 0 := by omega
      have hfun : wThetaTerm P s m = fun q : ℂ × ℂ =>
          P m * Complex.exp (-(((m + 1 : ℕ) : ℂ) ^ 2) * q.2) := by
        ext q; simp [wThetaTerm, hs0, heq]
      rw [hfun]
      refine h1.congr_fderiv ?_
      ext <;> (simp [wThetaTerm, hs, hs0, heq]; try ring)
    · have hfun : wThetaTerm P s m = fun _ : ℂ × ℂ => (0 : ℂ) := by
        ext q; simp [wThetaTerm, hs0]
      rw [hfun]
      refine (hasFDerivAt_const (0 : ℂ) p).congr_fderiv ?_
      ext <;> simp [wThetaTerm, hs, hs0]

private lemma wTheta_hasFDerivOn {P : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) {d : ℕ}
    (hP : ∀ m : ℕ, ‖P m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ d) (s : ℕ) :
    ∀ p ∈ (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}),
      HasFDerivAt (wTheta P s)
        (wTheta (fun j => -(((j + 1 : ℕ) : ℂ) ^ 2) * P j) s p •
            ContinuousLinearMap.snd ℂ ℂ ℂ +
          wTheta (fun j => ((j + 1 - s : ℕ) : ℂ) * P j) (s + 1) p •
            ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
  intro p₀ hp₀
  let r : ℝ := p₀.2.re / 2
  have hr : 0 < r := half_pos hp₀.2
  let V : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | r < w.re}
  have hVo : IsOpen V := Metric.isOpen_ball.prod (isOpen_lt continuous_const Complex.continuous_re)
  have hpV : p₀ ∈ V := ⟨hp₀.1, show r < p₀.2.re from half_lt_self hp₀.2⟩
  let P₁ : ℕ → ℂ := fun j => -(((j + 1 : ℕ) : ℂ) ^ 2) * P j
  let P₂ : ℕ → ℂ := fun j => ((j + 1 - s : ℕ) : ℂ) * P j
  have hP₁ : ∀ m : ℕ, ‖P₁ m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (d + 2) := fun m => by
    simp only [P₁, norm_mul, norm_neg, norm_pow, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hP m) (by positivity)).trans_eq (by ring)
  have hP₂ : ∀ m : ℕ, ‖P₂ m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (d + 1) := fun m => by
    simp only [P₂, norm_mul, Complex.norm_natCast]
    have hle : ((m + 1 - s : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    exact (mul_le_mul hle (hP m) (by positivity) (by positivity)).trans_eq (by ring)
  have hsn : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one fun v => by rw [one_mul]; exact norm_snd_le v
  have hfn : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v
  have hunif : TendstoUniformlyOn (fun N p => ∑ m ∈ Finset.range N, wThetaTerm P s m p)
      (wTheta P s) atTop V :=
    tendstoUniformlyOn_tsum_nat (wTheta_majorant_summable C hC d hr) fun m _ hp =>
      wThetaTerm_norm_le hC hP s m (by simpa [dist_zero_right] using hp.1) hp.2
  let gm' : ℕ → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun m p =>
    wThetaTerm P₁ s m p • ContinuousLinearMap.snd ℂ ℂ ℂ +
      wThetaTerm P₂ (s + 1) m p • ContinuousLinearMap.fst ℂ ℂ ℂ
  have hmaj1 := wTheta_majorant_summable C hC (d + 2) hr
  have hmaj2 := wTheta_majorant_summable C hC (d + 1) hr
  have hunif' : TendstoUniformlyOn (fun N p => ∑ m ∈ Finset.range N, gm' m p)
      (fun p => ∑' m : ℕ, gm' m p) atTop V :=
    tendstoUniformlyOn_tsum_nat (hmaj1.add hmaj2) fun m p hp => by
      have hp1 : ‖p.1‖ < 2 := by simpa [dist_zero_right] using hp.1
      have hb1 := wThetaTerm_norm_le hC hP₁ s m hp1 hp.2
      have hb2 := wThetaTerm_norm_le hC hP₂ (s + 1) m hp1 hp.2
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact (mul_le_mul hb1 hsn (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      · rw [norm_smul]
        exact (mul_le_mul hb2 hfn (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hfd := hasFDerivAt_of_tendstoUniformlyOn hVo hunif'
    (fun _ q _ => HasFDerivAt.fun_sum fun m _ => wThetaTerm_hasFDerivAt P s m q)
    (fun _ hq => hunif.tendsto_at hq) hpV
  have hs1 : Summable (fun m : ℕ => wThetaTerm P₁ s m p₀) :=
    Summable.of_norm_bounded hmaj1 fun m =>
      wThetaTerm_norm_le hC hP₁ s m (by simpa [dist_zero_right] using hpV.1) hpV.2
  have hs2 : Summable (fun m : ℕ => wThetaTerm P₂ (s + 1) m p₀) :=
    Summable.of_norm_bounded hmaj2 fun m =>
      wThetaTerm_norm_le hC hP₂ (s + 1) m (by simpa [dist_zero_right] using hpV.1) hpV.2
  have hsum : HasSum (fun m : ℕ => gm' m p₀)
      (wTheta P₁ s p₀ • ContinuousLinearMap.snd ℂ ℂ ℂ +
        wTheta P₂ (s + 1) p₀ • ContinuousLinearMap.fst ℂ ℂ ℂ) :=
    (hs1.hasSum.smul_const (ContinuousLinearMap.snd ℂ ℂ ℂ)).add
      (hs2.hasSum.smul_const (ContinuousLinearMap.fst ℂ ℂ ℂ))
  exact hfd.congr_fderiv hsum.tsum_eq

private lemma wTheta_contDiffOn (N : ℕ) :
    ∀ {P : ℕ → ℂ} {C : ℝ}, 0 ≤ C → ∀ {d : ℕ},
      (∀ m : ℕ, ‖P m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ d) → ∀ s : ℕ,
        ContDiffOn ℂ (N : ℕ∞) (wTheta P s)
          (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) := by
  have hUo : IsOpen (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) :=
    Metric.isOpen_ball.prod (isOpen_lt continuous_const Complex.continuous_re)
  induction N with
  | zero =>
    intro P C hC d hP s
    exact contDiffOn_zero.mpr fun p hp =>
      (wTheta_hasFDerivOn hC hP s p hp).continuousAt.continuousWithinAt
  | succ N ih =>
    intro P C hC d hP s
    have hfd := wTheta_hasFDerivOn hC hP s
    let P₁ : ℕ → ℂ := fun j => -(((j + 1 : ℕ) : ℂ) ^ 2) * P j
    let P₂ : ℕ → ℂ := fun j => ((j + 1 - s : ℕ) : ℂ) * P j
    have hP₁ : ∀ m : ℕ, ‖P₁ m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (d + 2) := fun m => by
      simp only [P₁, norm_mul, norm_neg, norm_pow, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (hP m) (by positivity)).trans_eq (by ring)
    have hP₂ : ∀ m : ℕ, ‖P₂ m‖ ≤ C * ((m + 1 : ℕ) : ℝ) ^ (d + 1) := fun m => by
      simp only [P₂, norm_mul, Complex.norm_natCast]
      have hle : ((m + 1 - s : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      exact (mul_le_mul hle (hP m) (by positivity) (by positivity)).trans_eq (by ring)
    have hdiff : DifferentiableOn ℂ (wTheta P s)
        (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) :=
      fun p hp => (hfd p hp).differentiableAt.differentiableWithinAt
    have hcd : ContDiffOn ℂ (N : ℕ∞)
        (fun p => wTheta P₁ s p • ContinuousLinearMap.snd ℂ ℂ ℂ +
          wTheta P₂ (s + 1) p • ContinuousLinearMap.fst ℂ ℂ ℂ)
        (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) :=
      ((ih hC hP₁ s).smul contDiffOn_const).add ((ih hC hP₂ (s + 1)).smul contDiffOn_const)
    have hcd' : ContDiffOn ℂ (N : ℕ∞) (fderiv ℂ (wTheta P s))
        (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) :=
      hcd.congr fun p hp => (hfd p hp).fderiv
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := (N : ℕ∞)) hUo).mpr
      ⟨hdiff, by simp, hcd'⟩

private lemma holoTheta_contDiffOn :
    ContDiffOn ℂ (⊤ : ℕ∞) (fun p : ℂ × ℂ => holoTheta p.1 p.2)
      (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) := by
  have heq : (fun p : ℂ × ℂ => holoTheta p.1 p.2) = wTheta (fun _ => 1) 0 := by
    ext p; simp [holoTheta, wTheta, wThetaTerm]
  rw [heq]
  exact contDiffOn_infty.mpr fun N =>
    wTheta_contDiffOn N (C := 1) zero_le_one (d := 0) (fun _ => by simp) 0

private def so2HeatExt (p : Matrix (Fin 2) (Fin 2) ℝ × ℝ) : ℝ :=
  1 + 2 * (holoTheta ((p.1 0 0 : ℂ) + Complex.I * (p.1 1 0 : ℂ)) (p.2 : ℂ)).re

private def so2Heat (g : so2Sub) (t : ℝ) : ℝ :=
  so2HeatExt (toMatrix g.1, t)

private lemma so2Heat_isSmooth : IsSmoothOnMatrixGroup so2Sub so2Heat := by
  refine ⟨so2OpenSet, so2HeatExt, ?_, ?_, ?_, fun _ _ _ => rfl⟩
  · have hc00 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
    have hc10 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2))
    exact isOpen_lt ((hc00.pow 2).add (hc10.pow 2)) continuous_const
  · intro g
    rcases g.2 with ⟨z, hz⟩
    have h00 : (toMatrix g.1) 0 0 = z.1.re := by rw [← hz]; rfl
    have h10 : (toMatrix g.1) 1 0 = z.1.im := by rw [← hz]; rfl
    change (toMatrix g.1) 0 0 ^ 2 + (toMatrix g.1) 1 0 ^ 2 < 2
    rw [h00, h10, rotMat_normSq z]; norm_num
  · have hholo_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => holoTheta p.1 p.2)
        (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) :=
      holoTheta_contDiffOn.restrict_scalars ℝ
    let emb : Matrix (Fin 2) (Fin 2) ℝ × ℝ → ℂ × ℂ :=
      fun p => ((p.1 0 0 : ℂ) + Complex.I * (p.1 1 0 : ℂ), (p.2 : ℂ))
    have hemb : ContDiff ℝ (⊤ : ℕ∞) emb := by
      have hrow : ∀ i j : Fin 2,
          ContDiff ℝ (⊤ : ℕ∞) (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ => p.1 i j) := fun i j => by
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ => p.1 i) :=
          (contDiff_apply ℝ (Fin 2 → ℝ) i).comp contDiff_fst
        exact (contDiff_apply ℝ ℝ j).comp h1
      exact ((Complex.ofRealCLM.contDiff.comp (hrow 0 0)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hrow 1 0)))).prodMk
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    have hmaps : MapsTo emb (so2OpenSet ×ˢ Ioi 0)
        (Metric.ball (0 : ℂ) 2 ×ˢ {w : ℂ | 0 < w.re}) := by
      rintro ⟨A, t⟩ ⟨hA, ht⟩
      refine ⟨?_, by simpa [emb] using ht⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖(A 0 0 : ℂ) + Complex.I * (A 1 0 : ℂ)‖ ^ 2 = A 0 0 ^ 2 + A 1 0 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have h : (A 0 0 : ℂ) + Complex.I * (A 1 0 : ℂ) = ⟨A 0 0, A 1 0⟩ := by
          apply Complex.ext <;> simp
        rw [h, Complex.normSq_mk]; ring
      have hlt : ‖(A 0 0 : ℂ) + Complex.I * (A 1 0 : ℂ)‖ ^ 2 < 2 ^ 2 := by
        rw [hsq]; change A 0 0 ^ 2 + A 1 0 ^ 2 < 2 at hA; linarith
      nlinarith [norm_nonneg ((A 0 0 : ℂ) + Complex.I * (A 1 0 : ℂ))]
    exact contDiffOn_const.add (contDiffOn_const.mul
      (Complex.reCLM.contDiff.comp_contDiffOn (hholo_smooth.comp hemb.contDiffOn hmaps)))

private lemma exp_decay_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t)) := by
  have hg : Summable (fun m : ℕ => Real.exp (-(((m + 1 : ℕ) : ℝ) * t))) :=
    (((summable_geometric_of_lt_one (r := Real.exp (-t)) (Real.exp_pos (-t)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).comp_injective Nat.succ_injective).congr
      fun m => by
        dsimp only [Function.comp_apply]
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun m => Real.exp_le_exp.mpr (by
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hsq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith)) hg

private lemma so2Heat_circle (z : Circle) {t : ℝ} (ht : 0 < t) :
    so2Heat (circleToSO2 z) t =
      1 + 2 * ∑' m : ℕ, Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) * ((z.1 ^ (m + 1)).re) := by
  have hz : ((toMatrix (circleToSO2 z).1 0 0 : ℂ) +
      Complex.I * (toMatrix (circleToSO2 z).1 1 0 : ℂ)) = z.1 := by
    have h0 : toMatrix (circleToSO2 z).1 0 0 = z.1.re := rfl
    have h1 : toMatrix (circleToSO2 z).1 1 0 = z.1.im := rfl
    rw [h0, h1, mul_comm Complex.I, Complex.re_add_im]
  unfold so2Heat so2HeatExt holoTheta
  rw [hz]
  have hs : Summable (fun m : ℕ =>
      Complex.exp (-(((m + 1 : ℕ) : ℂ) ^ 2) * (t : ℂ)) * z.1 ^ (m + 1)) :=
    Summable.of_norm_bounded (exp_decay_summable ht) fun m => by
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_exp]
      have hre : (-(((m + 1 : ℕ) : ℂ) ^ 2) * (t : ℂ)).re = -(((m + 1 : ℕ) : ℝ) ^ 2) * t := by
        have hc : -(((m + 1 : ℕ) : ℂ) ^ 2) * (t : ℂ) =
            ((-(((m + 1 : ℕ) : ℝ) ^ 2) * t : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [hre]
  rw [Complex.re_tsum hs]
  congr 2; refine tsum_congr fun m => ?_
  have hc : Complex.exp (-(((m + 1 : ℕ) : ℂ) ^ 2) * (t : ℂ)) =
      ((Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hc, Complex.re_ofReal_mul]

private lemma so2Heat_conj : IsConjugationInvariant so2Heat := fun g₁ g₂ _ _ => by
  obtain ⟨z₁, rfl⟩ := circleToSO2.surjective g₁
  obtain ⟨z₂, rfl⟩ := circleToSO2.surjective g₂
  rw [← circleToSO2_mul, ← circleToSO2_mul, mul_comm z₁ z₂]

private local instance so2MeasurableSpace : MeasurableSpace so2Sub := borel so2Sub
private local instance so2BorelSpace : BorelSpace so2Sub := ⟨rfl⟩
private local instance so2CompactInst : CompactSpace so2Sub := so2_compactSpace
private local instance so2SecondCount : SecondCountableTopology so2Sub :=
  circleToSO2.symm.isEmbedding.secondCountableTopology

private lemma circle_exp_add_two_pi (θ : ℝ) : Circle.exp (θ + 2 * Real.pi) = Circle.exp θ := by
  apply Subtype.ext
  rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h1 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * ↑Real.pi * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_two_pi_mul_I, mul_one]

private lemma exists_circle_exp (z : Circle) : ∃ θ : ℝ, Circle.exp θ = z :=
  ⟨Complex.arg z.1, Subtype.ext (by
    have h := Complex.norm_mul_exp_arg_mul_I z.1
    rw [Circle.norm_coe z, Complex.ofReal_one, one_mul] at h
    rwa [Circle.coe_exp])⟩

private lemma haar_integral_so2 (μ : Measure so2Sub) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {f : so2Sub → ℝ} (hf : Continuous f) :
    (∫ g : so2Sub, f g ∂μ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleToSO2 (Circle.exp θ)) := by
  let ν : Measure so2Sub :=
    Measure.map (fun θ : ℝ => circleToSO2 (Circle.exp θ))
      (ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Ioc 0 (2 * Real.pi)))
  have hmc : Continuous (fun θ : ℝ => circleToSO2 (Circle.exp θ)) :=
    circleToSO2.continuous.comp Circle.exp.continuous
  have hper : ∀ (f' : so2Sub → ℝ), Continuous f' → ∀ a : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f' (circleToSO2 (Circle.exp (a + θ)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f' (circleToSO2 (Circle.exp θ)) := fun f' hf' a => by
    have hp : Function.Periodic (fun θ : ℝ => f' (circleToSO2 (Circle.exp θ))) (2 * Real.pi) :=
      fun θ => by dsimp only; rw [circle_exp_add_two_pi]
    have hsh := intervalIntegral.integral_comp_add_left
      (fun θ : ℝ => f' (circleToSO2 (Circle.exp θ))) a (a := 0) (b := 2 * Real.pi)
    rw [add_zero] at hsh
    rw [hsh]
    simpa [zero_add] using hp.intervalIntegral_add_eq a 0
  have hν_int : ∀ g : so2Sub → ℝ, Continuous g →
      (∫ x : so2Sub, g x ∂ν) =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleToSO2 (Circle.exp θ)) :=
    fun g hg => by
      dsimp only [ν]
      rw [integral_map hmc.aemeasurable hg.aestronglyMeasurable, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        ← intervalIntegral.integral_of_le (by positivity)]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have h1 : (∫ _ : so2Sub, (1 : ℝ) ∂ν) = 1 := by
      rw [hν_int _ continuous_const]; simp; field_simp
    have hfin : ν univ < ⊤ := by
      dsimp only [ν]
      rw [Measure.map_apply hmc.measurable MeasurableSet.univ, Measure.smul_apply]
      simp [Real.volume_Ioc, ENNReal.mul_lt_top_iff]
    simp only [integral_const, Measure.real, smul_eq_mul, mul_one] at h1
    exact (ENNReal.toReal_eq_one_iff (ν univ)).mp h1⟩
  have hν_left : ν.IsMulLeftInvariant := ⟨fun g₀ => by
    obtain ⟨z₀, rfl⟩ := circleToSO2.surjective g₀
    obtain ⟨a, rfl⟩ := exists_circle_exp z₀
    ext S hS
    have hcomp : ((fun x : so2Sub => circleToSO2 (Circle.exp a) * x) ∘
        fun θ : ℝ => circleToSO2 (Circle.exp θ)) =
        fun θ : ℝ => circleToSO2 (Circle.exp (a + θ)) := by
      ext θ; simp [← circleToSO2_mul, Circle.exp_add]
    have hma : Continuous (fun θ : ℝ => circleToSO2 (Circle.exp (a + θ))) :=
      hmc.comp (continuous_const.add continuous_id)
    dsimp only [ν]
    rw [Measure.map_map (continuous_const_mul _).measurable hmc.measurable, hcomp,
      Measure.map_apply hma.measurable hS,
      Measure.map_apply hmc.measurable hS, Measure.smul_apply, Measure.smul_apply]
    congr 1
    have hperS : Function.Periodic
        (S.indicator (fun _ : so2Sub => (1 : ℝ)) ∘ fun θ : ℝ => circleToSO2 (Circle.exp θ))
        (2 * Real.pi) := fun θ => by
      dsimp only [Function.comp_apply]; rw [circle_exp_add_two_pi]
    have hmeas1 : MeasurableSet ((fun θ : ℝ => circleToSO2 (Circle.exp θ)) ⁻¹' S) :=
      hmc.measurable hS
    have hmeas2 : MeasurableSet ((fun θ : ℝ => circleToSO2 (Circle.exp (a + θ))) ⁻¹' S) :=
      (hmc.comp (continuous_const.add continuous_id')).measurable hS
    have hi : ∀ (T : Set ℝ), MeasurableSet T →
        (volume.restrict (Ioc 0 (2 * Real.pi)) T).toReal =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), T.indicator (fun _ : ℝ => (1 : ℝ)) θ := fun T hT => by
      rw [intervalIntegral.integral_of_le (by positivity), integral_indicator hT]
      simp [Measure.real, Measure.restrict_apply hT]
    have hIoc_lt : volume.restrict (Ioc 0 (2 * Real.pi)) univ < ⊤ := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hfin1 : volume.restrict (Ioc 0 (2 * Real.pi))
        ((fun θ : ℝ => circleToSO2 (Circle.exp (a + θ))) ⁻¹' S) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hIoc_lt).ne
    have hfin2 : volume.restrict (Ioc 0 (2 * Real.pi))
        ((fun θ : ℝ => circleToSO2 (Circle.exp θ)) ⁻¹' S) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (subset_univ _)) hIoc_lt).ne
    refine (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp ?_
    rw [hi _ hmeas2, hi _ hmeas1]
    have hind_eq : ∀ θ : ℝ,
        ((fun r : ℝ => circleToSO2 (Circle.exp (a + r))) ⁻¹' S).indicator (fun _ => (1 : ℝ)) θ =
          (S.indicator (fun _ : so2Sub => (1 : ℝ)) ∘
            fun r : ℝ => circleToSO2 (Circle.exp r)) (a + θ) := fun _ => rfl
    have hind_eq0 : ∀ θ : ℝ,
        ((fun r : ℝ => circleToSO2 (Circle.exp r)) ⁻¹' S).indicator (fun _ => (1 : ℝ)) θ =
          (S.indicator (fun _ : so2Sub => (1 : ℝ)) ∘
            fun r : ℝ => circleToSO2 (Circle.exp r)) θ := fun θ => by
      by_cases hm : circleToSO2 (Circle.exp θ) ∈ S <;> simp [hm]
    simp_rw [hind_eq, hind_eq0]
    have hsh := intervalIntegral.integral_comp_add_left
      (S.indicator (fun _ : so2Sub => (1 : ℝ)) ∘ fun r : ℝ => circleToSO2 (Circle.exp r))
      a (a := 0) (b := 2 * Real.pi)
    rw [add_zero] at hsh; rw [hsh]
    simpa [zero_add] using hperS.intervalIntegral_add_eq a 0⟩
  have : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν (univ : Set so2Sub) isCompact_univ
      ⟨1, by rw [interior_univ]; exact mem_univ 1⟩ (by simp [measure_univ]) (measure_ne_top ν univ)
  have heq : ν = μ := by
    have hc : ν = Measure.haarScalarFactor ν μ • μ := Measure.isMulLeftInvariant_eq_smul ν μ
    have hu := congr_arg (fun m : Measure so2Sub => (m univ).toReal) hc
    simp only [Measure.smul_apply, measure_univ, ENNReal.toReal_one,
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_toReal] at hu
    have hsf : Measure.haarScalarFactor ν μ = 1 := NNReal.eq hu.symm
    rw [hc, hsf, one_smul]
  rw [← heq, hν_int f hf]

private lemma int_cos_int_two_pi (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ)) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Real.sin ((m : ℝ) * s) / (m : ℝ))
          (Real.cos ((m : ℝ) * θ)) θ := fun θ _ => by
      have h1 := HasDerivAt.comp θ (Real.hasDerivAt_sin ((m : ℝ) * θ))
        ((hasDerivAt_id' θ).const_mul (m : ℝ))
      exact (h1.div_const (m : ℝ)).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)]
    have h2 : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [h2, Real.sin_int_mul_pi]; simp

private lemma circle_exp_pow_re (θ : ℝ) (n : ℕ) :
    (((Circle.exp θ).1) ^ n).re = Real.cos ((n : ℝ) * θ) := by
  have h : ((Circle.exp θ).1) ^ n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma so2Heat_theta (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    so2Heat (circleToSO2 (Circle.exp θ)) t =
      1 + 2 * ∑' m : ℕ, Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) *
        Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
  rw [so2Heat_circle (Circle.exp θ) ht]
  simp_rw [circle_exp_pow_re]

private lemma so2_toMatrix_cont : Continuous (fun g : so2Sub => toMatrix g.1) :=
  Units.continuous_val.comp continuous_subtype_val

private lemma so2Heat_cont {t : ℝ} (ht : 0 < t) : Continuous (fun g : so2Sub => so2Heat g t) := by
  obtain ⟨U, F, _, hgU, hFc, hFeq⟩ := so2Heat_isSmooth
  have hgc : Continuous (fun g : so2Sub => (toMatrix g.1, t)) :=
    so2_toMatrix_cont.prodMk continuous_const
  exact (hFc.continuousOn.comp_continuous hgc fun g => ⟨hgU g, ht⟩).congr
    fun g => hFeq g t ht

private lemma so2Heat_semigroup (μ : Measure so2Sub) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    SatisfiesGeneralizedSemigroup μ 1 so2Heat (fun t : ℝ => 2 * t) := by
  refine ⟨fun t ht => by positivity, fun g t ht => ?_⟩
  obtain ⟨z₁, hz₁⟩ := circleToSO2.surjective (g 0).1
  obtain ⟨z₂, hz₂⟩ := circleToSO2.surjective (g 0).2
  obtain ⟨θ₁, rfl⟩ := exists_circle_exp z₁
  obtain ⟨θ₂, rfl⟩ := exists_circle_exp z₂
  have hprod_rhs : (List.ofFn (fun j : Fin 1 => (g j).1 * (g j).2)).prod =
      circleToSO2 (Circle.exp (θ₁ + θ₂)) := by
    simp [← hz₁, ← hz₂, ← circleToSO2_mul, Circle.exp_add]
  have hc_int : Continuous (fun h : so2Sub =>
      ∏ j : Fin 1, (so2Heat ((g j).1 * h) t * so2Heat (h⁻¹ * (g j).2) t)) := by
    simp only [Fin.prod_univ_one]
    exact ((so2Heat_cont ht).comp (continuous_const.mul continuous_id)).mul
      ((so2Heat_cont ht).comp (continuous_inv.mul continuous_const))
  rw [haar_integral_so2 μ hc_int, hprod_rhs]
  let a : ℕ → ℝ := fun m =>
    if m = 0 then 1 else 2 * Real.exp (-((m : ℝ) ^ 2) * t)
  have ha_sum : Summable a := by
    rw [← summable_nat_add_iff 1]
    exact ((exp_decay_summable ht).mul_left 2).congr fun m => by simp [a]
  have hrep : ∀ φ : ℝ, so2Heat (circleToSO2 (Circle.exp φ)) t =
      ∑' m : ℕ, a m * Real.cos ((m : ℝ) * φ) := fun φ => by
    have hs : Summable (fun m : ℕ => a m * Real.cos ((m : ℝ) * φ)) :=
      Summable.of_norm_bounded ha_sum fun m => by
        have hann : 0 ≤ a m := by dsimp [a]; split_ifs <;> positivity
        rw [norm_mul, Real.norm_of_nonneg hann, Real.norm_eq_abs]
        exact mul_le_of_le_one_right hann (Real.abs_cos_le_one _)
    rw [hs.tsum_eq_zero_add, so2Heat_theta φ ht]
    simp only [a, ↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_assoc, tsum_mul_left]
  have hmode_int : ∀ m : ℕ,
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((m : ℝ) * (θ₁ + θ)) * so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t) =
      (if m = 0 then 1 else (1 / 2 : ℝ) * a m) * Real.cos ((m : ℝ) * (θ₁ + θ₂)) := fun m => by
    have hpair_int : ∀ k : ℕ,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((m : ℝ) * (θ₁ + θ)) * (a k * Real.cos ((k : ℝ) * (θ₂ - θ)))) =
        if k = m then
          (if m = 0 then 2 * Real.pi else Real.pi) * a m * Real.cos ((m : ℝ) * (θ₁ + θ₂))
        else 0 := fun k => by
      have htrig : ∀ θ : ℝ, Real.cos ((m : ℝ) * (θ₁ + θ)) * Real.cos ((k : ℝ) * (θ₂ - θ)) =
          (1 / 2 : ℝ) *
            (Real.cos ((m : ℝ) * θ₁ + (k : ℝ) * θ₂ + (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) +
            Real.cos ((m : ℝ) * θ₁ - (k : ℝ) * θ₂ + (((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ)) :=
        fun θ => by
          have c1 := Real.cos_add ((m : ℝ) * (θ₁ + θ)) ((k : ℝ) * (θ₂ - θ))
          have c2 := Real.cos_sub ((m : ℝ) * (θ₁ + θ)) ((k : ℝ) * (θ₂ - θ))
          have e1 : (m : ℝ) * θ₁ + (k : ℝ) * θ₂ + (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ =
              (m : ℝ) * (θ₁ + θ) + (k : ℝ) * (θ₂ - θ) := by push_cast; ring
          have e2 : (m : ℝ) * θ₁ - (k : ℝ) * θ₂ + (((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ =
              (m : ℝ) * (θ₁ + θ) - (k : ℝ) * (θ₂ - θ) := by push_cast; ring
          rw [e1, e2, c1, c2]; ring
      have hshift_cos : ∀ (α : ℝ) (r : ℤ),
          (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (α + (r : ℝ) * θ)) =
            if r = 0 then 2 * Real.pi * Real.cos α else 0 := fun α r => by
        have he : (fun θ : ℝ => Real.cos (α + (r : ℝ) * θ)) =
            fun θ : ℝ => Real.cos α * Real.cos ((r : ℝ) * θ) -
              Real.sin α * Real.sin ((r : ℝ) * θ) := by ext θ; exact Real.cos_add _ _
        have hsin0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((r : ℝ) * θ)) = 0 := by
          by_cases hr0 : r = 0
          · subst hr0; simp
          · have hr' : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr0
            have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
                HasDerivAt (fun s : ℝ => -Real.cos ((r : ℝ) * s) / (r : ℝ))
                  (Real.sin ((r : ℝ) * θ)) θ := fun θ _ => by
              have h1 := HasDerivAt.comp θ (Real.hasDerivAt_cos ((r : ℝ) * θ))
                ((hasDerivAt_id' θ).const_mul (r : ℝ))
              exact (h1.neg.div_const (r : ℝ)).congr_deriv (by field_simp)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((Real.continuous_sin.comp
                (continuous_const.mul continuous_id')).intervalIntegrable _ _)]
            have h2 : (r : ℝ) * (2 * Real.pi) = (r : ℝ) * 2 * Real.pi := by ring
            have hper : Real.cos ((r : ℝ) * (2 * Real.pi)) = 1 := by
              have h2' : (r : ℝ) * (2 * Real.pi) = ((r : ℤ) : ℝ) * (2 * Real.pi) := rfl
              simp [Real.cos_int_mul_two_pi r]
            rw [hper]; simp
        simp_rw [he]
        have hi_c : IntervalIntegrable
            (fun θ : ℝ => Real.cos α * Real.cos ((r : ℝ) * θ)) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _
        have hi_s : IntervalIntegrable
            (fun θ : ℝ => Real.sin α * Real.sin ((r : ℝ) * θ)) volume 0 (2 * Real.pi) :=
          (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi_c hi_s,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          int_cos_int_two_pi r, hsin0, mul_zero, sub_zero]
        split_ifs <;> ring
      have hl : (fun θ : ℝ =>
          Real.cos ((m : ℝ) * (θ₁ + θ)) * (a k * Real.cos ((k : ℝ) * (θ₂ - θ)))) =
          fun θ : ℝ => (a k / 2) *
            (Real.cos ((m : ℝ) * θ₁ + (k : ℝ) * θ₂ + (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) +
             Real.cos ((m : ℝ) * θ₁ - (k : ℝ) * θ₂ + (((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ)) := by
        ext θ; have := htrig θ; linear_combination a k * this
      simp_rw [hl]
      have hi_p : IntervalIntegrable (fun θ : ℝ =>
          Real.cos ((m : ℝ) * θ₁ + (k : ℝ) * θ₂ + (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ))
          volume 0 (2 * Real.pi) :=
        (Real.continuous_cos.comp (continuous_const.add
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi_q : IntervalIntegrable (fun θ : ℝ =>
          Real.cos ((m : ℝ) * θ₁ - (k : ℝ) * θ₂ + (((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ))
          volume 0 (2 * Real.pi) :=
        (Real.continuous_cos.comp (continuous_const.add
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_p hi_q,
        hshift_cos _ ((m : ℤ) - (k : ℤ)), hshift_cos _ ((m : ℤ) + (k : ℤ))]
      by_cases hkm : k = m
      · rw [hkm]
        by_cases hm0 : m = 0
        · rw [hm0]; simp; ring
        · have h1 : ((m : ℤ) - (m : ℤ)) = 0 := sub_self _
          have h2 : ((m : ℤ) + (m : ℤ)) ≠ 0 := by omega
          simp only [↓reduceIte, hm0, h1, h2, add_zero]
          rw [show (m : ℝ) * θ₁ + (m : ℝ) * θ₂ = (m : ℝ) * (θ₁ + θ₂) by ring]; ring
      · have h1 : ((m : ℤ) - (k : ℤ)) ≠ 0 := by omega
        have h2 : ((m : ℤ) + (k : ℤ)) ≠ 0 := by omega
        simp [hkm, h1, h2]
    have hunif : TendstoUniformlyOn
        (fun N (θ : ℝ) => ∑ k ∈ Finset.range N,
          Real.cos ((m : ℝ) * (θ₁ + θ)) * (a k * Real.cos ((k : ℝ) * (θ₂ - θ))))
        (fun θ : ℝ => Real.cos ((m : ℝ) * (θ₁ + θ)) *
          so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t)
        atTop (uIcc 0 (2 * Real.pi)) := by
      have heq : (fun θ : ℝ => Real.cos ((m : ℝ) * (θ₁ + θ)) *
          so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t) =
          fun θ : ℝ => ∑' k : ℕ,
            Real.cos ((m : ℝ) * (θ₁ + θ)) * (a k * Real.cos ((k : ℝ) * (θ₂ - θ))) := by
        ext θ; rw [hrep (θ₂ - θ), tsum_mul_left]
      rw [heq]
      refine tendstoUniformlyOn_tsum_nat ha_sum fun k θ _ => ?_
      have hann : 0 ≤ a k := by dsimp [a]; split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hann]
      calc |Real.cos ((m : ℝ) * (θ₁ + θ))| * (a k * |Real.cos ((k : ℝ) * (θ₂ - θ))|)
          ≤ 1 * (a k * 1) := mul_le_mul (Real.abs_cos_le_one _)
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hann)
            (by positivity) zero_le_one
        _ = a k := by ring
    have hkc : ∀ k : ℕ, Continuous (fun θ : ℝ =>
        Real.cos ((m : ℝ) * (θ₁ + θ)) * (a k * Real.cos ((k : ℝ) * (θ₂ - θ)))) :=
      fun _ => by fun_prop
    have hlim := tendsto_intervalIntegral_of_unif (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun _ => continuousOn_finsetSum _ fun k _ => (hkc k).continuousOn) hunif
    have hev : ∀ᶠ N : ℕ in atTop,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.range N,
          Real.cos ((m : ℝ) * (θ₁ + θ)) * (a k * Real.cos ((k : ℝ) * (θ₂ - θ)))) =
        (if m = 0 then 2 * Real.pi else Real.pi) * a m * Real.cos ((m : ℝ) * (θ₁ + θ₂)) := by
      refine eventually_atTop.mpr ⟨m + 1, fun N hN => ?_⟩
      rw [intervalIntegral.integral_finsetSum fun k _ => (hkc k).intervalIntegrable _ _]
      simp_rw [hpair_int]
      simp [Finset.mem_range.mpr hN]
    have hval : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((m : ℝ) * (θ₁ + θ)) * so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t) =
        (if m = 0 then 2 * Real.pi else Real.pi) * a m * Real.cos ((m : ℝ) * (θ₁ + θ₂)) :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    rw [hval]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    by_cases hm0 : m = 0
    · subst hm0; simp [a]; field_simp
    · simp only [hm0, ↓reduceIte]; field_simp
  have hrew : ∀ θ : ℝ,
      (∏ j : Fin 1, (so2Heat ((g j).1 * circleToSO2 (Circle.exp θ)) t *
        so2Heat ((circleToSO2 (Circle.exp θ))⁻¹ * (g j).2) t)) =
      so2Heat (circleToSO2 (Circle.exp (θ₁ + θ))) t *
        so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t := fun θ => by
    simp only [Fin.prod_univ_one, ← hz₁, ← hz₂]
    have hinv : (circleToSO2 (Circle.exp θ))⁻¹ = circleToSO2 (Circle.exp (-θ)) := by
      refine mul_left_cancel (a := circleToSO2 (Circle.exp θ)) ?_
      rw [mul_inv_cancel, ← circleToSO2_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
      apply Subtype.ext; exact rotGL.map_one.symm
    rw [hinv, ← circleToSO2_mul, ← circleToSO2_mul, ← Circle.exp_add, ← Circle.exp_add,
      show -θ + θ₂ = θ₂ - θ by ring]
  simp_rw [hrew]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (so2Heat_cont ht).continuousOn
  have hunif2 : TendstoUniformlyOn
      (fun N (θ : ℝ) => ∑ m ∈ Finset.range N,
        a m * (Real.cos ((m : ℝ) * (θ₁ + θ)) *
          so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t))
      (fun θ : ℝ => so2Heat (circleToSO2 (Circle.exp (θ₁ + θ))) t *
        so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t)
      atTop (uIcc 0 (2 * Real.pi)) := by
    have heq : (fun θ : ℝ => so2Heat (circleToSO2 (Circle.exp (θ₁ + θ))) t *
        so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t) =
        fun θ : ℝ => ∑' m : ℕ, a m * (Real.cos ((m : ℝ) * (θ₁ + θ)) *
          so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t) := by
      ext θ; rw [hrep (θ₁ + θ), ← tsum_mul_right]; simp_rw [mul_assoc]
    rw [heq]
    refine tendstoUniformlyOn_tsum_nat (ha_sum.mul_right (max M 0)) fun m θ _ => ?_
    have hann : 0 ≤ a m := by dsimp [a]; split_ifs <;> positivity
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hann]
    calc a m * (‖Real.cos ((m : ℝ) * (θ₁ + θ))‖ *
            ‖so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t‖)
        ≤ a m * (1 * max M 0) := mul_le_mul_of_nonneg_left
          (mul_le_mul (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
            ((hM _ (mem_univ _)).trans (le_max_left M 0)) (norm_nonneg _) zero_le_one) hann
      _ = a m * max M 0 := by ring
  have hmc2 : ∀ m : ℕ, Continuous (fun θ : ℝ =>
      a m * (Real.cos ((m : ℝ) * (θ₁ + θ)) *
        so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t)) := fun _ =>
    continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul (continuous_const.add continuous_id))).mul
        ((so2Heat_cont ht).comp (circleToSO2.continuous.comp
          ((map_continuous Circle.exp).comp (continuous_const.sub continuous_id)))))
  have hlim2 : Tendsto (fun N : ℕ =>
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range N,
        a m * (Real.cos ((m : ℝ) * (θ₁ + θ)) *
          so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t))) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        so2Heat (circleToSO2 (Circle.exp (θ₁ + θ))) t *
          so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t))) :=
    (tendsto_intervalIntegral_of_unif (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun _ => continuousOn_finsetSum _ fun m _ => (hmc2 m).continuousOn)
      hunif2).const_mul (2 * Real.pi)⁻¹
  have hfn2 : ∀ N : ℕ,
      (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range N,
        a m * (Real.cos ((m : ℝ) * (θ₁ + θ)) *
          so2Heat (circleToSO2 (Circle.exp (θ₂ - θ))) t)) =
      ∑ m ∈ Finset.range N, a m * ((if m = 0 then 1 else (1 / 2 : ℝ) * a m) *
        Real.cos ((m : ℝ) * (θ₁ + θ₂))) := fun N => by
    rw [intervalIntegral.integral_finsetSum fun m _ => (hmc2 m).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (a m),
      mul_assoc, hmode_int m]
  simp_rw [hfn2] at hlim2
  have hrhs_sum : HasSum (fun m : ℕ => a m * ((if m = 0 then 1 else (1 / 2 : ℝ) * a m) *
      Real.cos ((m : ℝ) * (θ₁ + θ₂))))
      (so2Heat (circleToSO2 (Circle.exp (θ₁ + θ₂))) (2 * t)) := by
    have h2t : 0 < 2 * t := by positivity
    have hs : HasSum (fun m : ℕ =>
        2 * (Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * (2 * t)) *
          Real.cos (((m + 1 : ℕ) : ℝ) * (θ₁ + θ₂))))
        (2 * ∑' m : ℕ, Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * (2 * t)) *
          Real.cos (((m + 1 : ℕ) : ℝ) * (θ₁ + θ₂))) := by
      have hs0 : Summable (fun m : ℕ =>
          Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * (2 * t)) *
            Real.cos (((m + 1 : ℕ) : ℝ) * (θ₁ + θ₂))) :=
        Summable.of_norm_bounded (exp_decay_summable h2t) fun m => by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      exact hs0.hasSum.mul_left 2
    rw [so2Heat_theta (θ₁ + θ₂) h2t, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, a, ↓reduceIte, Nat.cast_zero, zero_mul, Real.cos_zero,
      mul_one, add_sub_cancel_left]
    refine hs.congr_fun fun m => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hexp : Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) *
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) =
        Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * (2 * t)) := by
      rw [← Real.exp_add]; ring_nf
    push_cast at hexp ⊢
    linear_combination 2 * Real.cos (((m : ℝ) + 1) * (θ₁ + θ₂)) * hexp
  exact tendsto_nhds_unique hlim2 hrhs_sum.tendsto_sum_nat

private lemma so2Heat_nonconst (t : ℝ) (ht : 0 < t) :
    ∃ g₁ g₂ : so2Sub, so2Heat g₁ t ≠ so2Heat g₂ t := by
  refine ⟨circleToSO2 (Circle.exp 0), circleToSO2 (Circle.exp Real.pi), ?_⟩
  have hdiff : so2Heat (circleToSO2 (Circle.exp 0)) t >
        so2Heat (circleToSO2 (Circle.exp Real.pi)) t := by
      rw [so2Heat_theta 0 ht, so2Heat_theta Real.pi ht]
      have hs1 : Summable (fun m : ℕ =>
          Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) * Real.cos (((m + 1 : ℕ) : ℝ) * 0)) :=
        (exp_decay_summable ht).congr fun m => by simp
      have hs2 : Summable (fun m : ℕ =>
          Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi)) :=
        Summable.of_norm_bounded (exp_decay_summable ht) fun m => by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      have hlt : (∑' m : ℕ, Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) *
            Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi)) <
          ∑' m : ℕ, Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2) * t) *
            Real.cos (((m + 1 : ℕ) : ℝ) * 0) := by
        rw [hs2.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
        have h0 : Real.exp (-(((0 + 1 : ℕ) : ℝ) ^ 2) * t) *
            Real.cos (((0 + 1 : ℕ) : ℝ) * Real.pi) <
            Real.exp (-(((0 + 1 : ℕ) : ℝ) ^ 2) * t) *
              Real.cos (((0 + 1 : ℕ) : ℝ) * 0) := by
          norm_num [Real.cos_pi, Real.cos_zero]
          linarith [Real.exp_pos (-t)]
        have htail : (∑' m : ℕ, Real.exp (-(((m + 1 + 1 : ℕ) : ℝ) ^ 2) * t) *
              Real.cos (((m + 1 + 1 : ℕ) : ℝ) * Real.pi)) ≤
            ∑' m : ℕ, Real.exp (-(((m + 1 + 1 : ℕ) : ℝ) ^ 2) * t) *
              Real.cos (((m + 1 + 1 : ℕ) : ℝ) * 0) :=
          ((summable_nat_add_iff 1).mpr hs2).tsum_le_tsum
            (fun m => by
              simp only [mul_zero, Real.cos_zero, mul_one]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))
            ((summable_nat_add_iff 1).mpr hs1)
        linarith
      linarith
  exact hdiff.ne'

theorem disproof : ¬ (type_of% @OMA.S_mo_480715.main) := by
  intro hmain
  have : CompactSpace so2Sub := so2_compactSpace
  have : ConnectedSpace so2Sub := so2_connectedSpace
  have : Nontrivial so2Sub := so2_nontrivial
  let K0 : TopologicalSpace.PositiveCompacts so2Sub :=
    ⟨⟨(univ : Set so2Sub), isCompact_univ⟩, by rw [interior_univ]; exact univ_nonempty⟩
  let μ0 : Measure so2Sub := Measure.haarMeasure K0
  have : μ0.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure K0
  have hfin : μ0 univ ≠ ⊤ := measure_ne_top μ0 univ
  have hne0 : μ0 univ ≠ 0 := (isOpen_univ.measure_pos μ0 ⟨1, mem_univ 1⟩).ne'
  let μ : Measure so2Sub := (μ0 univ)⁻¹ • μ0
  have : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul μ0 (ENNReal.inv_ne_zero.mpr hfin)
    (ENNReal.inv_ne_top.mpr hne0)
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hfin]⟩
  obtain ⟨ρ2, φ2, hsm, _, ⟨_, hconv2⟩, ⟨t₀, ht₀, g₁, g₂, hne⟩, _⟩ :=
    hmain 2 so2Sub so2_isClosed so2_compactSpace so2_connectedSpace so2_nontrivial μ
      inferInstance inferInstance so2Heat so2Heat_isSmooth so2Heat_conj
      (so2Heat_semigroup μ) so2Heat_nonconst 2 (by norm_num)
  have hf_cont : Continuous (fun g : so2Sub => ρ2 g t₀) := by
    obtain ⟨U, F, _, hgU, hFc, hFeq⟩ := hsm
    have hgc : Continuous (fun g : so2Sub => (toMatrix g.1, t₀)) :=
      so2_toMatrix_cont.prodMk continuous_const
    exact (hFc.continuousOn.comp_continuous hgc fun g => ⟨hgU g, ht₀⟩).congr
      fun g => hFeq g t₀ ht₀
  have hconst := k2_constant_of_connected μ hf_cont (F := fun g => ρ2 g (φ2 t₀))
    fun a₁ a₂ a₃ a₄ => by
      have h := hconv2 ![(a₁, a₂), (a₃, a₄)] t₀ ht₀
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one] at h
      simpa only [mul_assoc] using h
  exact hne ((hconst g₁).trans (hconst g₂).symm)

end

end MO480715

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480715.main) :=
  MO480715.disproof
