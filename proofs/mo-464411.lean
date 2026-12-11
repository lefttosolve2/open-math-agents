import OMAStatements.S_mo_464411
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Stability of normalized Sturm–Liouville eigenstates

Problem: https://mathoverflow.net/questions/464411/convergence-of-eigenfunctions
Credit: @romechenko
The quasi-derivative representation is from Savchuk and Shkalikov
(https://doi.org/10.1007/BF02674332). We use the formulation and initial-state
normalization proposed by @samuelmichelich.

An integral comparison bounds the smooth states and their pairwise differences
in terms of integrals of the coefficient sizes and differences. Hölder's inequality
then makes the latter differences small. Completeness yields a uniform limit and
the same coefficient bounds let us pass to the integral equations. Compactness
of the sphere of initial states supplies the converging subsequence.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace OMA.S_mo_464411

private theorem integrable_Icc_of_continuous {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn f (Icc a b) :=
  hf.integrableOn_compact isCompact_Icc

private theorem interval_of_Icc {E : Type*} [NormedAddCommGroup E]
    {a b x : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Icc a b)) (hx : x ∈ Icc a b) :
    IntervalIntegrable f volume a x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
  exact hf.mono_set fun _ ht => ⟨ht.1.le, ht.2.trans hx.2⟩

/-- Integral Gronwall for continuous coefficients, in the form used for the smooth approximants. -/
private theorem integral_comparison {a b δ : ℝ} (hab : a ≤ b) {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hg₀ : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hle : ∀ x ∈ Icc a b, w x ≤ δ + ∫ t in a..x, g t * w t)
    {x : ℝ} (hx : x ∈ Icc a b) :
    w x ≤ δ * Real.exp (∫ t in a..x, g t) := by
  let G (t : ℝ) := ∫ s in a..t, g s
  let W (t : ℝ) := δ + ∫ s in a..t, g s * w s
  have hgw : ContinuousOn (fun s => g s * w s) (Icc a b) := hg.mul hw
  have hGi := integrable_Icc_of_continuous hg
  have hWi := integrable_Icc_of_continuous hgw
  have hGc : ContinuousOn G (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval (by simpa [uIcc_of_le hab] using hGi)
  have hWc : ContinuousOn W (Icc a b) := by
    apply continuousOn_const.add
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval (by simpa [uIcc_of_le hab] using hWi)
  have deriv_primitive {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
      (hfi : IntegrableOn f (Icc a b)) {t : ℝ} (ht : t ∈ interior (Icc a b)) :
      HasDerivAt (fun z => ∫ s in a..z, f s) (f t) t := by
    have hmem : Icc a b ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
    apply intervalIntegral.integral_hasDerivAt_right (interval_of_Icc hfi (interior_subset ht))
    · exact ⟨Icc a b, hmem, hfi.aestronglyMeasurable⟩
    · exact (hf t (interior_subset ht)).continuousAt hmem
  have hanti : AntitoneOn (fun t => W t * Real.exp (-G t)) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (hWc.mul (Real.continuous_exp.comp_continuousOn hGc.neg)) (f' := fun t => (g t * (w t - W t)) * Real.exp (-G t)) ?_ ?_
    · intro t ht
      have hdG : HasDerivAt G (g t) t := deriv_primitive hg hGi ht
      have hdW : HasDerivAt W (g t * w t) t :=
        (deriv_primitive hgw hWi ht).const_add δ
      have heq : (g t * (w t - W t)) * Real.exp (-G t) =
          g t * w t * Real.exp (-G t) + W t * (Real.exp (-G t) * -g t) := by ring
      rw [heq]
      exact (hdW.mul hdG.neg.exp).hasDerivWithinAt
    · intro t ht
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hg₀ _ (interior_subset ht))
          (sub_nonpos.mpr (hle _ (interior_subset ht)))) (Real.exp_nonneg _)
  have hbound : W x * Real.exp (-G x) ≤ δ := by
    simpa [W, G] using hanti (show a ∈ Icc a b from ⟨le_rfl, hab⟩) hx hx.1
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg (G x))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact (hle x hx).trans hmul

private noncomputable def size (u : ℝ → ℂ) (e : ℂ) (t : ℝ) : ℝ :=
  (1 + ‖u t‖)^2 + ‖e‖

private noncomputable def gap (u v : ℝ → ℂ) (e κ : ℂ) (t : ℝ) : ℝ :=
  (2 + ‖u t‖ + ‖v t‖) * ‖u t - v t‖ + ‖e - κ‖

private theorem size_nonneg (u : ℝ → ℂ) (e : ℂ) (t : ℝ) : 0 ≤ size u e t := by
  unfold size
  positivity

private theorem gap_nonneg (u v : ℝ → ℂ) (e κ : ℂ) (t : ℝ) : 0 ≤ gap u v e κ t := by
  unfold gap
  positivity

private theorem system_add (u : ℝ → ℂ) (e : ℂ) (t : ℝ) (v w : Eigenstate) :
    system u e t (v + w) = system u e t v + system u e t w := by
  ext <;> simp [system] <;> ring

private theorem system_bound (u : ℝ → ℂ) (e : ℂ) (t : ℝ) (z : Eigenstate) :
    ‖system u e t z‖ ≤ size u e t * ‖z‖ := by
  have h₁ : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have h₂ : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  have he : ‖e + (u t)^2‖ ≤ ‖e‖ + ‖u t‖^2 := by
    exact (norm_add_le e ((u t)^(2 : ℕ))).trans_eq
      (congrArg (fun x : ℝ => ‖e‖ + x) (Complex.norm_pow (u t) 2))
  change max ‖u t * z.1 + z.2‖ ‖-(e + (u t)^2) * z.1 - u t * z.2‖ ≤ _
  rw [max_le_iff]
  constructor
  · calc
      ‖u t * z.1 + z.2‖ ≤ ‖u t‖ * ‖z.1‖ + ‖z.2‖ := by
        simpa [norm_mul] using norm_add_le (u t * z.1) z.2
      _ ≤ ‖u t‖ * ‖z‖ + ‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) h₂
      _ ≤ size u e t * ‖z‖ := by
        rw [← add_one_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold size
        nlinarith [norm_nonneg (u t), norm_nonneg e, sq_nonneg ‖u t‖]
  · calc
      ‖-(e + (u t)^2) * z.1 - u t * z.2‖ ≤ ‖e + (u t)^2‖ * ‖z.1‖ + ‖u t‖ * ‖z.2‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [Complex.norm_mul, Complex.norm_mul, norm_neg]
      _ ≤ (‖e‖ + ‖u t‖^2) * ‖z‖ + ‖u t‖ * ‖z‖ :=
        add_le_add (mul_le_mul he h₁ (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      _ ≤ size u e t * ‖z‖ := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold size
        nlinarith [norm_nonneg (u t)]

private theorem system_gap (u v : ℝ → ℂ) (e κ : ℂ) (t : ℝ) (z : Eigenstate) :
    ‖system u e t z - system v κ t z‖ ≤ gap u v e κ t * ‖z‖ := by
  have h₁ : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have h₂ : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  have hcoef : ‖(e - κ) + (u t - v t) * (u t + v t)‖ ≤
      ‖e - κ‖ + ‖u t - v t‖ * (‖u t‖ + ‖v t‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    gcongr
    exact norm_add_le _ _
  have heq : system u e t z - system v κ t z =
      ((u t - v t) * z.1,
        -((e - κ) + (u t - v t) * (u t + v t)) * z.1 - (u t - v t) * z.2) := by
    ext <;> simp [system] <;> ring
  rw [heq, Prod.norm_def, max_le_iff]
  constructor
  · rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold gap
    nlinarith [norm_nonneg (u t - v t), norm_nonneg (u t), norm_nonneg (v t),
      norm_nonneg (e - κ), mul_nonneg (norm_nonneg (u t)) (norm_nonneg (u t - v t)),
      mul_nonneg (norm_nonneg (v t)) (norm_nonneg (u t - v t))]
  · calc
      _ ≤ ‖(e - κ) + (u t - v t) * (u t + v t)‖ * ‖z.1‖ + ‖u t - v t‖ * ‖z.2‖ := by
        simpa only [Complex.norm_mul, norm_neg] using
          norm_sub_le (-((e - κ) + (u t - v t) * (u t + v t)) * z.1)
            ((u t - v t) * z.2)
      _ ≤ (‖e - κ‖ + ‖u t - v t‖ * (‖u t‖ + ‖v t‖)) * ‖z‖ + ‖u t - v t‖ * ‖z‖ :=
        add_le_add (mul_le_mul hcoef h₁ (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      _ ≤ gap u v e κ t * ‖z‖ := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold gap
        nlinarith [norm_nonneg (u t - v t)]

private noncomputable def l2 {E : Type*} [NormedAddCommGroup E] (μ : Measure ℝ)
    (f : ℝ → E) : ℝ := (eLpNorm f 2 μ).toReal

private theorem l2_nonneg {E : Type*} [NormedAddCommGroup E] (μ : Measure ℝ)
    (f : ℝ → E) : 0 ≤ l2 μ f := ENNReal.toReal_nonneg

private theorem l2_add_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2 μ (f + g) ≤ l2 μ f + l2 μ g := by
  unfold l2
  rw [← Lp.norm_toLp (f + g) (hf.add hg), MemLp.toLp_add,
    ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact norm_add_le _ _

private theorem l2_norm {E : Type*} [NormedAddCommGroup E] (μ : Measure ℝ)
    (f : ℝ → E) : l2 μ (fun t => ‖f t‖) = l2 μ f := by
  rw [l2, eLpNorm_norm]
  rfl

private theorem l2_sqrt_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    l2 μ f = Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂μ) := by
  rw [l2, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo]
  have hhalf : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simp only [← Real.rpow_natCast _ 2, Nat.cast_ofNat]

private theorem holder_two {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t) :
    (∫ t, f t * g t ∂μ) ≤ l2 μ f * l2 μ g := by
  have htwo : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hp : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg htwo
    (Eventually.of_forall hf₀) (Eventually.of_forall hg₀) (hp.symm ▸ hf) (hp.symm ▸ hg)
  rw [l2_sqrt_integral hf, l2_sqrt_integral hg]
  simpa only [Pi.zero_apply, Real.norm_of_nonneg (hf₀ _), Real.norm_of_nonneg (hg₀ _),
    Real.rpow_two, Real.sqrt_eq_rpow, one_div] using h

private theorem integral_size_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ → ℂ} (hu : MemLp u 2 μ) (e : ℂ) :
    (∫ t, size u e t ∂μ) ≤ (l2 μ (fun _ => (1 : ℝ)) + l2 μ u)^2 + μ.real univ * ‖e‖ := by
  let f : ℝ → ℝ := fun t => 1 + ‖u t‖
  have hc : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const _
  have hf : MemLp f 2 μ := hc.add hu.norm
  have hfi : Integrable (f ^ 2) μ := by
    simpa only [pow_two, Pi.mul_apply] using hf.integrable_mul hf
  have hle : l2 μ f ≤ l2 μ (fun _ : ℝ => (1 : ℝ)) + l2 μ u := by
    change l2 μ ((fun _ : ℝ => (1 : ℝ)) + fun t => ‖u t‖) ≤ _
    rw [← l2_norm μ u] at *
    exact l2_add_le hc hu.norm
  have hnorm : (∫ t, f t ^ 2 ∂μ) = l2 μ f ^ 2 := by
    rw [l2_sqrt_integral hf]
    simp only [Real.norm_of_nonneg (show 0 ≤ f _ by dsimp [f]; positivity)]
    exact (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm
  change (∫ t, (f ^ 2) t + ‖e‖ ∂μ) ≤ _
  rw [integral_add hfi (integrable_const ‖e‖), integral_const]
  change (∫ t, f t ^ 2 ∂μ) + μ.real univ * ‖e‖ ≤ _
  rw [hnorm]
  gcongr
  exact l2_nonneg μ f

private theorem integrable_size {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ → ℂ} (hu : MemLp u 2 μ) (e : ℂ) : Integrable (size u e) μ := by
  let f : ℝ → ℝ := fun t => 1 + ‖u t‖
  have hf : MemLp f 2 μ := (memLp_const (1 : ℝ)).add hu.norm
  have heq : size u e = (f * f) + fun _ => ‖e‖ := by
    funext t
    simp [size, f, pow_two]
  rw [heq]
  exact (hf.integrable_mul hf).add (integrable_const ‖e‖)

private theorem gap_integrable_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u v : ℝ → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (e κ : ℂ) :
    Integrable (gap u v e κ) μ ∧
    (∫ t, gap u v e κ t ∂μ) ≤
      (l2 μ (fun _ => (2 : ℝ)) + l2 μ u + l2 μ v) * l2 μ (u - v) +
        μ.real univ * ‖e - κ‖ := by
  let f : ℝ → ℝ := fun t => 2 + ‖u t‖ + ‖v t‖
  let g : ℝ → ℝ := fun t => ‖u t - v t‖
  have hc : MemLp (fun _ : ℝ => (2 : ℝ)) 2 μ := memLp_const _
  have hf : MemLp f 2 μ := (hc.add hu.norm).add hv.norm
  have hg : MemLp g 2 μ := (hu.sub hv).norm
  have hfg : Integrable (f * g) μ := hf.integrable_mul hg
  have he : Integrable (fun _ => ‖e - κ‖) μ := integrable_const _
  refine ⟨hfg.add he, ?_⟩
  change (∫ t, (f * g) t + ‖e - κ‖ ∂μ) ≤ _
  rw [integral_add hfg he, integral_const]
  simp only [smul_eq_mul]
  apply add_le_add_left
  have h := holder_two hf hg (fun _ => by dsimp [f]; positivity) (fun _ => norm_nonneg _)
  refine h.trans (mul_le_mul ?_ (le_of_eq (l2_norm μ (u - v))) (l2_nonneg μ g) (add_nonneg (add_nonneg (l2_nonneg μ _) (l2_nonneg μ _)) (l2_nonneg μ _)))
  exact (l2_add_le (hc.add hu.norm) hv.norm).trans (by
    simpa only [l2_norm] using add_le_add_left (l2_add_le hc hu.norm) (l2 μ (fun t => ‖v t‖)))

private theorem continuousOn_system {a b : ℝ} {u : ℝ → ℂ} {e : ℂ}
    {z : ℝ → Eigenstate} (hu : ContinuousOn u (Icc a b)) (hz : ContinuousOn z (Icc a b)) :
    ContinuousOn (fun t => system u e t (z t)) (Icc a b) := by
  exact ((hu.mul hz.fst).add hz.snd).prodMk
    (((continuousOn_const.add (hu.pow 2)).neg.mul hz.fst).sub (hu.mul hz.snd))

private theorem interval_le_full {a b x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Icc a b)
    (hf : IntegrableOn f (Icc a b)) (h₀ : ∀ t, 0 ≤ f t) :
    (∫ t in a..x, f t) ≤ ∫ t in Icc a b, f t := by
  have hab := hx.1.trans hx.2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Eventually.of_forall h₀) (interval_of_Icc hf ⟨hab, le_rfl⟩)

private theorem sup_state_bound {a b : ℝ} {B : BoundaryMap} {u : ℝ → ℂ} {e : ℂ}
    {z : ℝ → Eigenstate} (hu : ContinuousOn u (Icc a b))
    (hz : IsNormalizedEigenstate a b B u e z) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖z x‖ ≤ Real.exp (∫ t in Icc a b, size u e t) := by
  have hs : ContinuousOn (size u e) (Icc a b) :=
    ((continuousOn_const.add hu.norm).pow 2).add continuousOn_const
  have hsz : ContinuousOn (fun t => system u e t (z t)) (Icc a b) :=
    continuousOn_system hu hz.1
  have h : ∀ t ∈ Icc a b, ‖z t‖ ≤ (1 : ℝ) + ∫ s in a..t, size u e s * ‖z s‖ := by
    intro t ht
    rw [hz.2.2.2 t ht]
    refine (norm_add_le _ _).trans ?_
    rw [hz.2.1]
    gcongr
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    exact intervalIntegral.integral_mono_on ht.1
      (interval_of_Icc (integrable_Icc_of_continuous hsz.norm) ht)
      (interval_of_Icc (integrable_Icc_of_continuous (hs.mul hz.1.norm)) ht)
      (fun s _ => system_bound u e s (z s))
  have hc := integral_comparison (hx.1.trans hx.2) hs hz.1.norm
    (fun t _ => size_nonneg u e t) h hx
  rw [one_mul] at hc
  exact hc.trans (Real.exp_le_exp.mpr
    (interval_le_full hx (integrable_Icc_of_continuous hs) (size_nonneg u e)))

private theorem system_pair_gap (u v : ℝ → ℂ) (e κ : ℂ) (t : ℝ) (z w : Eigenstate) :
    ‖system u e t z - system v κ t w‖ ≤
      size u e t * ‖z - w‖ + gap u v e κ t * ‖w‖ := by
  have heq : system u e t z = system u e t (z - w) + system u e t w := by
    rw [← system_add, sub_add_cancel]
  conv_lhs => rw [heq, add_sub_assoc]
  exact (norm_add_le _ _).trans
    (add_le_add (system_bound u e t (z - w)) (system_gap u v e κ t w))

private theorem difference_bound {a b : ℝ} {B : BoundaryMap} {u v : ℝ → ℂ} {e κ : ℂ}
    {z w : ℝ → Eigenstate} (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hz : IsNormalizedEigenstate a b B u e z)
    (hw : IsNormalizedEigenstate a b B v κ w)
    {K M : ℝ} (hM : 0 ≤ M) (hsize : (∫ t in Icc a b, size u e t) ≤ K)
    (hstate : ∀ t ∈ Icc a b, ‖w t‖ ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖z x - w x‖ ≤ (‖z a - w a‖ + M * (∫ t in Icc a b, gap u v e κ t)) * Real.exp K := by
  let f (t : ℝ) := system u e t (z t) - system v κ t (w t)
  let y (t : ℝ) := ‖z t - w t‖
  let D := ‖z a - w a‖ + M * (∫ t in Icc a b, gap u v e κ t)
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (mul_nonneg hM (integral_nonneg (gap_nonneg u v e κ)))
  have hf : ContinuousOn f (Icc a b) :=
    (continuousOn_system hu hz.1).sub (continuousOn_system hv hw.1)
  have hy : ContinuousOn y (Icc a b) := (hz.1.sub hw.1).norm
  have hs : ContinuousOn (size u e) (Icc a b) :=
    ((continuousOn_const.add hu.norm).pow 2).add continuousOn_const
  have hg : ContinuousOn (gap u v e κ) (Icc a b) :=
    (((continuousOn_const.add hu.norm).add hv.norm).mul (hu.sub hv).norm).add continuousOn_const
  have hsz := integrable_Icc_of_continuous (continuousOn_system (e := e) hu hz.1)
  have hsw := integrable_Icc_of_continuous (continuousOn_system (e := κ) hv hw.1)
  have hgy : IntegrableOn (fun t => size u e t * y t) (Icc a b) :=
    integrable_Icc_of_continuous (hs.mul hy)
  have hgM : IntegrableOn (fun t => M * gap u v e κ t) (Icc a b) :=
    integrable_Icc_of_continuous (continuousOn_const.mul hg)
  have hle : ∀ t ∈ Icc a b, y t ≤ D + ∫ s in a..t, size u e s * y s := by
    intro t ht
    have hid : z t - w t = (z a - w a) + ∫ s in a..t, f s := by
      calc
        _ = (z a + ∫ s in a..t, system u e s (z s)) -
            (w a + ∫ s in a..t, system v κ s (w s)) :=
          congrArg₂ (· - ·) (hz.2.2.2 t ht) (hw.2.2.2 t ht)
        _ = _ := by
          dsimp [f]
          rw [intervalIntegral.integral_sub (interval_of_Icc hsz ht) (interval_of_Icc hsw ht)]
          abel
    have hi : ‖∫ s in a..t, f s‖ ≤ (∫ s in a..t, size u e s * y s) +
        M * (∫ s in Icc a b, gap u v e κ s) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      calc
        _ ≤ ∫ s in a..t, size u e s * y s + M * gap u v e κ s := by
          refine intervalIntegral.integral_mono_on ht.1
            (interval_of_Icc (integrable_Icc_of_continuous hf.norm) ht)
            ((interval_of_Icc hgy ht).add (interval_of_Icc hgM ht)) ?_
          intro s hs'
          exact (system_pair_gap u v e κ s (z s) (w s)).trans (by
            rw [mul_comm M]
            exact add_le_add_right (mul_le_mul_of_nonneg_left (hstate s ⟨hs'.1, hs'.2.trans ht.2⟩)
              (gap_nonneg u v e κ s)) (size u e s * y s))
        _ ≤ _ := by
          rw [intervalIntegral.integral_add (interval_of_Icc hgy ht) (interval_of_Icc hgM ht),
            intervalIntegral.integral_const_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (interval_le_full ht (integrable_Icc_of_continuous hg) (gap_nonneg u v e κ)) hM) _
    change ‖z t - w t‖ ≤ _
    rw [hid]
    exact (norm_add_le _ _).trans (by dsimp [D]; linarith)
  refine (integral_comparison (hx.1.trans hx.2) hs hy (fun t _ => size_nonneg u e t) hle hx).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((interval_le_full hx (integrable_Icc_of_continuous hs)
      (size_nonneg u e)).trans hsize)) hD

private theorem integrable_system {a b : ℝ} {u : ℝ → ℂ} {e : ℂ} {z : ℝ → Eigenstate}
    (hu : MemLp u 2 (volume.restrict (Icc a b))) (hz : ContinuousOn z (Icc a b)) :
    IntegrableOn (fun t => system u e t (z t)) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hzc := hz.aestronglyMeasurable measurableSet_Icc (μ := volume)
  have huc := hu.1
  apply ((integrable_size hu e).mul_const M).mono'
  · exact ((huc.mul hzc.fst).add hzc.snd).prodMk
      (((aestronglyMeasurable_const.add (huc.pow 2)).neg.mul hzc.fst).sub (huc.mul hzc.snd))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact (system_bound u e t (z t)).trans
      (mul_le_mul_of_nonneg_left (hM t ht) (size_nonneg u e t))

private theorem integral_system_difference_bound
    {a b : ℝ} {u v : ℝ → ℂ} {e κ : ℂ} {z w : ℝ → Eigenstate}
    (hu : MemLp u 2 (volume.restrict (Icc a b))) (hv : MemLp v 2 (volume.restrict (Icc a b)))
    (hz : ContinuousOn z (Icc a b)) (hw : ContinuousOn w (Icc a b))
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hd : ∀ t ∈ Icc a b, ‖z t - w t‖ ≤ r) (hb : ∀ t ∈ Icc a b, ‖w t‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖(∫ t in a..x, system u e t (z t)) - (∫ t in a..x, system v κ t (w t))‖ ≤
      (∫ t in Icc a b, size u e t) * r + (∫ t in Icc a b, gap u v e κ t) * M := by
  have hsz := interval_of_Icc (integrable_system (e := e) hu hz) hx
  have hsw := interval_of_Icc (integrable_system (e := κ) hv hw) hx
  have hs := integrable_size hu e
  have hg := (gap_integrable_bound hu hv e κ).1
  have hsr := interval_of_Icc (hs.mul_const r) hx
  have hgM := interval_of_Icc (hg.mul_const M) hx
  rw [← intervalIntegral.integral_sub hsz hsw]
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
  calc
    _ ≤ ∫ t in a..x, size u e t * r + gap u v e κ t * M := by
      refine intervalIntegral.integral_mono_on hx.1 (hsz.sub hsw).norm (hsr.add hgM) ?_
      intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
      exact (system_pair_gap u v e κ t (z t) (w t)).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hd t ht') (size_nonneg u e t))
        (mul_le_mul_of_nonneg_left (hb t ht') (gap_nonneg u v e κ t)))
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hsr hgM, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const]
      exact add_le_add (mul_le_mul_of_nonneg_right (interval_le_full hx hs (size_nonneg u e)) hr)
        (mul_le_mul_of_nonneg_right (interval_le_full hx hg (gap_nonneg u v e κ)) hM)

private theorem convergesOn_of_uniform {a b : ℝ} {V : ℕ → ℝ → Eigenstate} {v : ℝ → Eigenstate}
    (h : TendstoUniformlyOn V v atTop (Icc a b)) : ConvergesOn a b V v := by
  refine ⟨h, ?_⟩
  let μ := volume.restrict (Icc a b)
  let C := μ univ ^ (1 / (2 : ℝ))
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  change Tendsto (fun n => eLpNorm (fun x => (V n x).1 - (v x).1) 2 μ) atTop (𝓝 0)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hmul : Tendsto (fun r : ℝ => ENNReal.ofReal r * C) (𝓝 0) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0) (Or.inr hC))
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp (hmul.eventually_lt_const hδ)
  have hε' : ENNReal.ofReal (ε / 2) * C < δ :=
    hbound (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) (ε / 2) (by positivity)] with n hn
  refine le_trans ?_ hε'.le
  have hnorm : ∀ᵐ x ∂μ, ‖(V n x).1 - (v x).1‖ ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have := hn x hx
    rw [dist_comm, dist_eq_norm] at this
    exact (le_max_left _ _).trans this.le
  simpa [C, mul_comm, one_div] using eLpNorm_le_of_ae_bound (p := 2) hnorm

private theorem limit_with_initial {a b : ℝ} (hab : a < b) {B : BoundaryMap}
    {u : ℝ → ℂ} {U : ℕ → ℝ → ℂ} {e : ℂ} {Λ : ℕ → ℂ} {V : ℕ → ℝ → Eigenstate}
    {v₀ : Eigenstate} (hu : MemLp u 2 (volume.restrict (Icc a b)))
    (hUc : ∀ n, ContinuousOn (U n) (Icc a b))
    (hU : ∀ n, MemLp (U n) 2 (volume.restrict (Icc a b)))
    (hUlim : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Icc a b))) atTop (𝓝 0))
    (hΛ : Tendsto Λ atTop (𝓝 e))
    (hV : ∀ n, IsNormalizedEigenstate a b B (U n) (Λ n) (V n))
    (h₀ : Tendsto (fun n => V n a) atTop (𝓝 v₀)) :
    ∃ v : ℝ → Eigenstate, v a = v₀ ∧ IsNormalizedEigenstate a b B u e v ∧
      ConvergesOn a b V v := by
  let μ := volume.restrict (Icc a b)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let UL (n : ℕ) : Lp ℂ 2 μ := (hU n).toLp (U n)
  let uL : Lp ℂ 2 μ := hu.toLp u
  have hUL : Tendsto UL atTop (𝓝 uL) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Lp.dist_edist, UL, uL, Lp.edist_toLp_toLp]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hUlim
  have hUnorm (n : ℕ) : ‖UL n‖ = l2 μ (U n) := Lp.norm_toLp _ _
  have hunorm : ‖uL‖ = l2 μ u := Lp.norm_toLp _ _
  let R := l2 μ u + 1
  let S := ‖e‖ + 1
  let K := (l2 μ (fun _ => (1 : ℝ)) + R)^2 + μ.real univ * S
  let M := Real.exp K
  have hR : 0 ≤ R := add_nonneg (l2_nonneg ..) zero_le_one
  have hR' : l2 μ u ≤ R := le_add_of_nonneg_right zero_le_one
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hup : ∀ᶠ n in atTop, l2 μ (U n) ≤ R := by
    have h := hUL.norm.eventually_le_const (show ‖uL‖ < R by rw [hunorm]; dsimp [R]; linarith)
    exact h.mono fun n hn => (hUnorm n) ▸ hn
  have hΛp : ∀ᶠ n in atTop, ‖Λ n‖ ≤ S :=
    hΛ.norm.eventually_le_const (by dsimp [S]; linarith)
  have hsize : ∀ᶠ n in atTop, (∫ t in Icc a b, size (U n) (Λ n) t) ≤ K := by
    filter_upwards [hup, hΛp] with n hUn hΛn
    refine (integral_size_bound (hU n) (Λ n)).trans ?_
    dsimp [K]
    gcongr
    exact add_nonneg (l2_nonneg ..) (l2_nonneg ..)
  have hstate : ∀ᶠ n in atTop, ∀ x ∈ Icc a b, ‖V n x‖ ≤ M := by
    filter_upwards [hsize] with n hn x hx
    exact (sup_state_bound (hUc n) (hV n) hx).trans (Real.exp_le_exp.mpr hn)
  let P : Filter (ℕ × ℕ) := atTop ×ˢ atTop
  have hl2_diff {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
      l2 μ (f - g) = ‖hf.toLp f - hg.toLp g‖ := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    rfl
  let L := l2 μ (fun _ => (2 : ℝ)) + R + R
  have hgap {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
      (hfR : l2 μ f ≤ R) (hgR : l2 μ g ≤ R) (j k : ℂ) :
      (∫ t in Icc a b, gap f g j k t) ≤ L * ‖hf.toLp f - hg.toLp g‖ + μ.real univ * ‖j - k‖ := by
    refine (gap_integrable_bound hf hg j k).2.trans ?_
    rw [hl2_diff hf hg]
    dsimp [L]
    gcongr
  have hδ : Tendsto (fun p : ℕ × ℕ =>
      (‖V p.1 a - V p.2 a‖ + M *
        (L * ‖UL p.1 - UL p.2‖ + μ.real univ * ‖Λ p.1 - Λ p.2‖)) * M) P (𝓝 0) := by
    have hU2 := (((hUL.comp tendsto_fst).sub (hUL.comp tendsto_snd)).norm : Tendsto _ P _)
    have hΛ2 := (((hΛ.comp tendsto_fst).sub (hΛ.comp tendsto_snd)).norm : Tendsto _ P _)
    have hV2 := (((h₀.comp tendsto_fst).sub (h₀.comp tendsto_snd)).norm : Tendsto _ P _)
    simpa using
      (hV2.add (((hU2.const_mul L).add (hΛ2.const_mul (μ.real univ))).const_mul M)).mul_const M
  have hc : UniformCauchySeqOn V atTop (Icc a b) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have hevent : ∀ᶠ p in P, ∀ x ∈ Icc a b, dist (V p.1 x) (V p.2 x) < ε := by
      filter_upwards [tendsto_fst.eventually hsize, tendsto_snd.eventually hstate,
        tendsto_fst.eventually hup, tendsto_snd.eventually hup, hδ.eventually_lt_const hε] with
        p hs hw hhf hhg hlt x hx
      rw [dist_eq_norm]
      refine (difference_bound (hUc p.1) (hUc p.2) (hV p.1) (hV p.2) hM hs hw hx).trans_lt ?_
      refine lt_of_le_of_lt ?_ hlt
      gcongr
      exact hgap (hU p.1) (hU p.2) hhf hhg _ _
    change ∀ᶠ _ in atTop ×ˢ atTop, _ at hevent
    rw [prod_atTop_atTop_eq, eventually_atTop] at hevent
    obtain ⟨⟨n₀, m₀⟩, hnm⟩ := hevent
    exact ⟨max n₀ m₀, fun n hn m hm => hnm (n, m) ⟨(le_max_left ..).trans hn, (le_max_right ..).trans hm⟩⟩
  have hex : ∀ x : ℝ, ∃ z : Eigenstate, x ∈ Icc a b →
      Tendsto (fun n => V n x) atTop (𝓝 z) := by
    intro x
    by_cases hx : x ∈ Icc a b
    · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hc.cauchy_map hx)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => False.elim (hx h)⟩
  choose v hv using hex
  have hlim : TendstoUniformlyOn V v atTop (Icc a b) :=
    hc.tendstoUniformlyOn_of_tendsto fun x hx => hv x hx
  have hvc : ContinuousOn v (Icc a b) :=
    hlim.continuousOn (Frequently.of_forall fun n => (hV n).1)
  have hva : v a = v₀ := tendsto_nhds_unique (hv a ha) h₀
  have hnva : ‖v a‖ = 1 :=
    tendsto_nhds_unique ((hv a ha).norm) (by simpa only [(hV _).2.1] using tendsto_const_nhds)
  have hB : B (v a, v b) = 0 := by
    apply tendsto_nhds_unique (B.continuous.tendsto _ |>.comp ((hv a ha).prodMk_nhds (hv b hb)))
    convert (tendsto_const_nhds (x := (0 : Eigenstate))) using 1
    funext n
    exact (hV n).2.2.1
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  have hMv₀ : 0 ≤ Mv := (norm_nonneg (v a)).trans (hMv a ha)
  have hg0 : Tendsto (fun n => ∫ t in Icc a b, gap (U n) u (Λ n) e t) atTop (𝓝 0) := by
    have hbnd := ((((hUL.sub tendsto_const_nhds).norm).const_mul L).add
      (((hΛ.sub tendsto_const_nhds).norm).const_mul (μ.real univ)) :
      Tendsto (fun n => L * ‖UL n - uL‖ + μ.real univ * ‖Λ n - e‖) atTop _)
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (gap_nonneg (U n) u (Λ n) e))
      (hup.mono fun n hn => hgap (hU n) hu hn hR' (Λ n) e) ?_
    simpa using hbnd
  refine ⟨v, hva, ⟨hvc, hnva, hB, ?_⟩, convergesOn_of_uniform hlim⟩
  intro x hx
  have hi : Tendsto (fun n => ∫ t in a..x, system (U n) (Λ n) t (V n t)) atTop
      (𝓝 (∫ t in a..x, system u e t (v t))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let r := ε / (2 * (|K| + 1))
    have hr : 0 < r := by dsimp [r]; positivity
    have hrK : K * r ≤ ε / 2 := by
      dsimp [r]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (|K| + 1))]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hε.le]
    have hsmall : ∀ᶠ n in atTop, (∫ t in Icc a b, gap (U n) u (Λ n) e t) * Mv < ε / 2 := by
      apply (show Tendsto (fun n => (∫ t in Icc a b, gap (U n) u (Λ n) e t) * Mv) atTop
          (𝓝 0) from by simpa using hg0.mul_const Mv).eventually_lt_const
      positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim r hr, hsize, hsmall] with n hn hs hsm
    have hdiff : ∀ t ∈ Icc a b, ‖V n t - v t‖ ≤ r := by
      intro t ht
      have h := hn t ht
      rw [dist_comm, dist_eq_norm] at h
      exact h.le
    have hdi := integral_system_difference_bound (e := Λ n) (κ := e) (hU n) hu (hV n).1 hvc hr.le hMv₀ hdiff hMv hx
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    linarith [hdi, (mul_le_mul_of_nonneg_right hs hr.le).trans hrK]
  have hsum := (hv a ha).add hi
  exact tendsto_nhds_unique (hv x hx) (hsum.congr fun n => ((hV n).2.2.2 x hx).symm)

end OMA.S_mo_464411

open OMA.S_mo_464411 in
theorem OMA.solution : type_of% @OMA.S_mo_464411.main := by
  intro a b hab B u U μ hu hUc hU hUlim e Λ hΛ V hV
  have hUc' : ∀ n, ContinuousOn (U n) (Icc a b) := fun n => (hUc n).continuous.continuousOn
  constructor
  · have hcompact : IsCompact (Metric.sphere (0 : Eigenstate) 1) := isCompact_sphere _ _
    obtain ⟨v₀, -, φ, hφ, hv₀⟩ := hcompact.tendsto_subseq
      (x := fun n => V n a) (fun n => by simpa [Metric.mem_sphere, dist_zero_right] using (hV n).2.1)
    have hφ' := hφ.tendsto_atTop
    obtain ⟨v, -, hv, hconv⟩ := limit_with_initial hab hu (fun n => hUc' (φ n))
      (fun n => hU (φ n)) (hUlim.comp hφ') (hΛ.comp hφ') (fun n => hV (φ n)) hv₀
    exact ⟨v, φ, hφ, hv, hconv⟩
  · intro v₀ hv₀
    exact limit_with_initial hab hu hUc' hU hUlim hΛ hV hv₀
