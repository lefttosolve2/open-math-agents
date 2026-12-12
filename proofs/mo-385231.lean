import OMAStatements.S_mo_385231
import Mathlib

-- Credit: @treybeathard-jpg

open OMA.S_mo_385231
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff Manifold

namespace SobolevAlgebra

/-- Approximation in the uniform norm on K and the L¹ norms of the coordinate derivatives. -/
def PolyApprox {n : ℕ} (K : Set (Space n)) (f : Space n → ℂ)
    (g : Fin n → Space n → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial (Fin n) ℂ,
    (∀ x ∈ K, ‖eval p x - f x‖ < ε) ∧ (∀ i, (∫ x in K, ‖coordDeriv (eval p) i x - g i x‖) < ε)

theorem contDiff_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : ContDiff ℝ ∞ (eval p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show eval (MvPolynomial.C c : MvPolynomial (Fin n) ℂ) = (fun _ => c) by
      funext x
      exact MvPolynomial.eval_C _]
    exact contDiff_const
  | add p q hp hq =>
    rw [show eval (p + q) = (fun x => eval p x + eval q x) by
      funext x
      exact MvPolynomial.eval_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ ∞ (fun x : Space n => (x i : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    rw [show eval (p * MvPolynomial.X i) = (fun x => eval p x * (x i : ℂ)) by
      funext x
      simp only [eval, MvPolynomial.eval_mul, MvPolynomial.eval_X]]
    exact hp.mul hi

end SobolevAlgebra

namespace SobolevAlgebra

open Metric

variable {n : ℕ}

noncomputable def peakBase (R : ℝ) (x : Space n) : ℝ := 1 - ‖x‖ ^ 2 / R ^ 2

noncomputable def peakMass (R : ℝ) (m : ℕ) : ℝ :=
  ∫ x in closedBall (0 : Space n) R, peakBase R x ^ m

theorem peakBase_nonneg {R : ℝ} (hR : 0 < R) {x : Space n}
    (hx : x ∈ closedBall (0 : Space n) R) : 0 ≤ peakBase R x := by
  simp only [mem_closedBall, dist_zero_right] at hx
  unfold peakBase
  apply sub_nonneg.mpr
  apply (div_le_one (pow_pos hR 2)).mpr
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem peakBase_continuous (R : ℝ) :
    Continuous (peakBase (n := n) R) := by unfold peakBase; fun_prop

theorem peakMass_pos {R : ℝ} (hR : 0 < R) (m : ℕ) : 0 < peakMass (n := n) R m := by
  have hi : IntegrableOn (fun x : Space n => peakBase R x ^ m) (closedBall 0 R) :=
    ((peakBase_continuous (n := n) R).pow m).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi).mpr
  · replace hR : 0 < R / 2 := by positivity
    refine (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hR⟩).trans_le (measure_mono ?_)
    intro x hx
    have hnx : ‖x‖ < R / 2 := by simpa only [mem_ball, dist_zero_right] using hx
    have hr : R / 2 < R := by linarith
    have hxb : x ∈ closedBall 0 R := by simpa only [mem_closedBall, dist_zero_right] using (hnx.trans hr).le
    have hp : 0 < peakBase R x := by
      have hR' : 0 < R := by linarith
      unfold peakBase
      apply sub_pos.mpr
      apply (div_lt_one (pow_pos hR' 2)).mpr
      exact pow_lt_pow_left₀ (hnx.trans hr) (norm_nonneg _) (by decide)
    exact ⟨(pow_pos hp m).ne', hxb⟩
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx using
      pow_nonneg (peakBase_nonneg hR hx) m

theorem peak_tendsto {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {R : ℝ} (hR : 0 < R) {g : Space n → Y}
    (hg : IntegrableOn g (closedBall 0 R)) (hc : ContinuousAt g 0) :
    Tendsto (fun m : ℕ => (peakMass (n := n) R m)⁻¹ •
      ∫ x in closedBall 0 R, peakBase R x ^ m • g x) atTop (𝓝 (g 0)) := by
  apply tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_integrableOn
    (isCompact_closedBall _ _) (peakBase_continuous R).continuousOn ?_ ?_ ?_ ?_ hg
    hc.continuousWithinAt
  · intro x _ hx
    have hpos : 0 < ‖x‖ ^ 2 / R ^ 2 := by positivity
    simpa [peakBase] using sub_lt_self (1 : ℝ) hpos
  · intro x hx
    exact peakBase_nonneg hR hx
  · simp [peakBase]
  · exact subset_closure (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR))

end SobolevAlgebra

namespace SobolevAlgebra

open Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
private theorem integrable_affine {f : X → Y} {μ : Measure X} [μ.IsAddHaarMeasure]
    (hf : Integrable f μ) {r : ℝ} (hr : r ≠ 0) (z : X) :
    Integrable (fun x => f (r • x + z)) μ :=
  ((measurePreserving_add_right μ z).integrable_comp_of_integrable hf).comp_smul hr

omit [NormedSpace ℝ Y] in
private theorem affineDifference_continuousAt_of_continuous {f : X → Y}
    {μ : Measure X} [μ.IsAddHaarMeasure] (hf : Continuous f) (hK : HasCompactSupport f) :
    ContinuousAt (fun p : ℝ × X => ∫ x, ‖f (p.1 • x + p.2) - f x‖ ∂μ) (1, 0) := by
  obtain ⟨A, hA⟩ := hK.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuous hf
  let B : Set X := closedBall 0 (2 * (max A 0 + 1))
  apply continuousAt_of_dominated (bound := B.indicator (fun _ => 2 * max C 0))
  · exact Eventually.of_forall fun p => (show Continuous (fun x => ‖f (p.1 • x + p.2) - f x‖)
      by fun_prop).aestronglyMeasurable
  · have h₁ : ∀ᶠ p : ℝ × X in 𝓝 (1, (0 : X)), 1/2 < p.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (by norm_num))
    have h₂ : ∀ᶠ p : ℝ × X in 𝓝 (1, (0 : X)), ‖p.2‖ < 1 := by
      have h : ContinuousAt (fun p : ℝ × X => ‖p.2‖) (1, 0) :=
        continuous_snd.norm.continuousAt
      exact h.eventually (by simpa using gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h₁, h₂] with p hp hq
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (norm_nonneg _)]
      have h₃ := (hC (p.1 • x + p.2)).trans (le_max_left C 0)
      have h₄ := (hC x).trans (le_max_left C 0)
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [indicator_of_notMem hx]
      have hnorm : 2 * (max A 0 + 1) < ‖x‖ := by
        simpa only [B, mem_closedBall, dist_zero_right, not_le] using hx
      have hs : x ∉ tsupport f := by
        intro hh
        have hr : ‖x‖ ≤ A := by simpa only [mem_closedBall, dist_zero_right] using hA hh
        linarith [le_max_left A (0 : ℝ), le_max_right A (0 : ℝ)]
      have ht : p.1 • x + p.2 ∉ tsupport f := by
        intro hh
        have hr : ‖p.1 • x + p.2‖ ≤ A := by
          simpa only [mem_closedBall, dist_zero_right] using hA hh
        have hle := norm_sub_le (p.1 • x + p.2) p.2
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ p.1)] at hle
        have hlo : (1/2 : ℝ) * ‖x‖ ≤ p.1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)
        linarith [le_max_left A (0 : ℝ)]
      rw [image_eq_zero_of_notMem_tsupport hs, image_eq_zero_of_notMem_tsupport ht]
      simp
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  · exact Eventually.of_forall fun x => (show Continuous fun p : ℝ × X =>
      ‖f (p.1 • x + p.2) - f x‖ by fun_prop).continuousAt

theorem affineDifference_continuousAt {f : X → Y} {μ : Measure X} [μ.IsAddHaarMeasure]
    (hf : Integrable f μ) :
    ContinuousAt (fun p : ℝ × X => ∫ x, ‖f (p.1 • x + p.2) - f x‖ ∂μ) (1, 0) := by
  rw [ContinuousAt, show (∫ x, ‖f ((1 : ℝ) • x + (0 : X)) - f x‖ ∂μ) = 0 by simp,
    Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgK, hfg, hgc, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le (ε := ε/8) (by positivity)
  have hnear : ∀ᶠ p : ℝ × X in 𝓝 (1, (0 : X)), p.1 ≠ 0 := by
    have h : ContinuousAt (fun p : ℝ × X => p.1) (1, 0) := continuous_fst.continuousAt
    filter_upwards [h.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with p hp
    exact hp.ne'
  have hr : ∀ᶠ p : ℝ × X in 𝓝 (1, (0 : X)), |(p.1 ^ Module.finrank ℝ X)⁻¹| < 2 := by
    have hc : ContinuousAt (fun p : ℝ × X => |(p.1 ^ Module.finrank ℝ X)⁻¹|) (1, 0) :=
      ((continuous_fst.pow _).continuousAt.inv₀ (by simp)).abs
    exact hc.eventually (by simpa using gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hg0 := affineDifference_continuousAt_of_continuous (μ := μ) hgc hgK
  rw [ContinuousAt, show (∫ x, ‖g ((1 : ℝ) • x + (0 : X)) - g x‖ ∂μ) = 0 by simp,
    Metric.tendsto_nhds] at hg0
  filter_upwards [hnear, hr, hg0 (ε/2) (by positivity)] with p hpn hpr hpg
  have hfnonneg : 0 ≤ ∫ x, ‖f (p.1 • x + p.2) - f x‖ ∂μ :=
    integral_nonneg fun _ => norm_nonneg _
  have hgnonneg : 0 ≤ ∫ x, ‖g (p.1 • x + p.2) - g x‖ ∂μ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgnonneg] at hpg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfnonneg]
  have I1 : Integrable (fun x => ‖f (p.1 • x + p.2) - g (p.1 • x + p.2)‖) μ :=
    (integrable_affine (hf.sub hgi) hpn p.2).norm
  have I2 : Integrable (fun x => ‖g (p.1 • x + p.2) - g x‖) μ :=
    ((integrable_affine hgi hpn p.2).sub hgi).norm
  have I3 : Integrable (fun x => ‖f x - g x‖) μ := (hf.sub hgi).norm
  have hint :
      (∫ x, ‖f (p.1 • x + p.2) - g (p.1 • x + p.2)‖ ∂μ) =
        |(p.1 ^ Module.finrank ℝ X)⁻¹| * (∫ x, ‖f x - g x‖ ∂μ) := by
    rw [Measure.integral_comp_smul μ (fun x => ‖f (x + p.2) - g (x + p.2)‖),
      integral_add_right_eq_self (fun x => ‖f x - g x‖)]
    rfl
  calc
    (∫ x, ‖f (p.1 • x + p.2) - f x‖ ∂μ)
      ≤ ∫ x, ‖f (p.1 • x + p.2) - g (p.1 • x + p.2)‖ +
         ‖g (p.1 • x + p.2) - g x‖ + ‖f x - g x‖ ∂μ := by
        apply integral_mono ((integrable_affine hf hpn p.2).sub hf).norm
          (show Integrable (fun x => ‖f (p.1 • x + p.2) - g (p.1 • x + p.2)‖ +
            ‖g (p.1 • x + p.2) - g x‖ + ‖f x - g x‖) μ from (I1.add I2).add I3)
        intro x
        calc
          ‖f (p.1 • x + p.2) - f x‖
            = ‖(f (p.1 • x + p.2) - g (p.1 • x + p.2)) +
                (g (p.1 • x + p.2) - g x) + (g x - f x)‖ := by abel_nf
          _ ≤ _ := by
            dsimp only
            rw [norm_sub_rev (f x) (g x)]
            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by
      rw [integral_add
        (show Integrable (fun x => ‖f (p.1 • x + p.2) - g (p.1 • x + p.2)‖ +
          ‖g (p.1 • x + p.2) - g x‖) μ from I1.add I2)
        I3, integral_add I1 I2, hint]
      have hnn : 0 ≤ ∫ x, ‖f x - g x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hpr.le hnn
      linarith

end SobolevAlgebra

namespace SobolevAlgebra

variable {n : ℕ}

/-- Integrability of a test function times data integrable on a set containing its support. -/
private theorem integrable_smul_test {K : Set (Space n)} (hK : IsCompact K)
    {φ : Space n → ℝ} {f : Space n → ℂ} (hφ : Continuous φ)
    (hs : Function.support φ ⊆ K) (hf : IntegrableOn f K) :
    Integrable (fun x => φ x • f x) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  have hi : IntegrableOn (fun x => φ x • f x) K := by
    apply Integrable.mono' (hf.norm.const_mul C)
      (hφ.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    change ‖φ x • f x‖ ≤ C * ‖f x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  have heq : K.indicator (fun x => φ x • f x) = (fun x => φ x • f x) := by
    ext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hz : φ x = 0 := Function.notMem_support.mp (fun hm => hx (hs hm))
      rw [hz, zero_smul]
  rw [← heq]
  exact (integrable_indicator_iff hK.measurableSet).mpr hi

private theorem integral_test_restrict {U : Set (Space n)} {φ : Space n → ℝ}
    (hs : Function.support φ ⊆ U) (f : Space n → ℂ) :
    (∫ x in U, φ x • f x) = ∫ x, φ x • f x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : φ x = 0 := Function.notMem_support.mp (fun hm => hx (hs hm))
  rw [hz, zero_smul]

theorem weakJet_of_smooth {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f) (U : Set (Space n)) :
    WeakJet U f (coordDeriv f) := by
  intro i φ hs hc hU
  have hφ : Function.support φ ⊆ tsupport φ := subset_closure
  have hφ' : Function.support (coordDeriv φ i) ⊆ tsupport φ :=
    subset_closure.trans (tsupport_fderiv_apply_subset ℝ _)
  have hcφ' : Continuous (coordDeriv φ i) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf' : Continuous (coordDeriv f i) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_test_restrict (hφ'.trans hU), integral_test_restrict (hφ.trans hU)]
  have H1 : Integrable (fun x => coordDeriv φ i x • f x) :=
    integrable_smul_test hc.isCompact hcφ' hφ' (hf.continuous.continuousOn.integrableOn_compact hc.isCompact)
  have H2 : Integrable (fun x => φ x • coordDeriv f i x) :=
    integrable_smul_test hc.isCompact hs.continuous hφ (hcf'.continuousOn.integrableOn_compact hc.isCompact)
  have H3 : Integrable (fun x => φ x • f x) :=
    integrable_smul_test hc.isCompact hs.continuous hφ (hf.continuous.continuousOn.integrableOn_compact hc.isCompact)
  have heq : (∫ x, φ x • coordDeriv f i x) = -(∫ x, coordDeriv φ i x • f x) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      H1 H2 H3 (fun x _ => hs.differentiable (by simp) x)
      (fun x _ => hf.differentiable (by simp) x)
  linear_combination heq

end SobolevAlgebra

namespace SobolevAlgebra

open Metric

variable {n : ℕ}

noncomputable def peakKernel (R : ℝ) (m : ℕ) (z : Space n) : ℝ :=
  (closedBall (0 : Space n) R).indicator (fun y => (peakMass (n := n) R m)⁻¹ * peakBase R y ^ m) z

theorem peakKernel_measurable (R : ℝ) (m : ℕ) :
    Measurable (peakKernel (n := n) R m) :=
  ((continuous_const.mul ((peakBase_continuous (n := n) R).pow m)).measurable).indicator
    measurableSet_closedBall

theorem peakKernel_integrable (R : ℝ) (m : ℕ) :
    Integrable (peakKernel (n := n) R m) := by
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  exact ((continuous_const.mul ((peakBase_continuous (n := n) R).pow m)).continuousOn).integrableOn_compact
    (isCompact_closedBall _ _)

theorem peakKernel_nonneg {R : ℝ} (hR : 0 < R) (m : ℕ) (z : Space n) : 0 ≤ peakKernel R m z := by
  by_cases hz : z ∈ closedBall 0 R
  · rw [peakKernel, indicator_of_mem hz]
    exact mul_nonneg (inv_nonneg.mpr (peakMass_pos (n := n) hR m).le)
      (pow_nonneg (peakBase_nonneg hR hz) _)
  · rw [peakKernel, indicator_of_notMem hz]

theorem integral_peakKernel {R : ℝ} (hR : 0 < R) (m : ℕ) :
    (∫ z, peakKernel (n := n) R m z) = 1 := by
  simp only [peakKernel, integral_indicator measurableSet_closedBall, integral_const_mul]
  exact inv_mul_cancel₀ (peakMass_pos (n := n) hR m).ne'

noncomputable def peakConvolve (R : ℝ) (m : ℕ) (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ z, peakKernel R m z • g (x - z)

theorem peakConvolve_L1 {R : ℝ} (hR : 0 < R) {g : Space n → ℂ} (hg : Integrable g)
    (hgm : Measurable g) :
    Tendsto (fun m => ∫ x, ‖peakConvolve R m g x - g x‖) atTop (𝓝 0) := by
  let D (z : Space n) : ℝ := ∫ x, ‖g (x-z) - g x‖
  have hD_c : ContinuousAt D 0 := by
    unfold D
    have hc : ContinuousAt (fun z : Space n => ((1 : ℝ), -z)) 0 := by fun_prop
    have hg' : ContinuousAt (fun p : ℝ × Space n => ∫ x, ‖g (p.1 • x + p.2) - g x‖)
        ((fun z : Space n => ((1 : ℝ), -z)) 0) := by
      simpa only [neg_zero] using affineDifference_continuousAt hg
    have ht := hg'.comp (f := fun z : Space n => ((1 : ℝ), -z)) hc
    simpa only [Function.comp_def, one_smul, sub_eq_add_neg] using ht
  have hD0 : D 0 = 0 := by simp [D]
  have hD_meas : AEStronglyMeasurable D (volume : Measure (Space n)) := by
    have hm : Measurable (fun p : Space n × Space n => ‖g (p.2-p.1) - g p.2‖) := by fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hD_bdd (z : Space n) : ‖D z‖ ≤ 2 * ∫ x, ‖g x‖ := by
    unfold D
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc
      (∫ x, ‖g (x - z) - g x‖) ≤ ∫ x, ‖g (x - z)‖ + ‖g x‖ := by
        apply integral_mono ((hg.comp_sub_right z).sub hg).norm
          (show Integrable (fun x => ‖g (x-z)‖ + ‖g x‖) from (hg.comp_sub_right z).norm.add hg.norm)
        exact fun _ => norm_sub_le _ _
      _ = 2 * ∫ x, ‖g x‖ := by
        calc
          (∫ x, ‖g (x-z)‖ + ‖g x‖) = (∫ x, ‖g (x-z)‖) + (∫ x, ‖g x‖) :=
            integral_add (f := fun x => ‖g (x-z)‖) (g := fun x => ‖g x‖)
              (hg.comp_sub_right z).norm hg.norm
          _ = 2 * ∫ x, ‖g x‖ := by
            rw [integral_sub_right_eq_self (fun x => ‖g x‖), two_mul]
  have hD_int : IntegrableOn D (closedBall 0 R) :=
    Integrable.mono' (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
      hD_meas.restrict (Eventually.of_forall hD_bdd)
  have ht := peak_tendsto hR hD_int hD_c
  rw [hD0] at ht
  have ht' : Tendsto (fun m => ∫ z, peakKernel R m z * D z) atTop (𝓝 0) := by
    convert ht using 1
    funext m
    simp only [peakKernel, ← indicator_mul_left, integral_indicator measurableSet_closedBall,
      smul_eq_mul, mul_assoc, integral_const_mul]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
  let k : Space n → ℝ := peakKernel R m
  have hk : Integrable k := peakKernel_integrable R m
  let H (x z : Space n) : ℝ := k z * ‖g (x-z) - g x‖
  have hH : Integrable (Function.uncurry H) ((volume : Measure (Space n)).prod volume) := by
    have i1 : Integrable (fun z : Space n × Space n => k z.2 * ‖g (z.1-z.2)‖)
        (volume.prod volume) :=
      hk.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.norm
    have i2 : Integrable (fun z : Space n × Space n => k z.2 * ‖g z.1‖)
        (volume.prod volume) := by
      convert hg.norm.mul_prod hk using 1
      funext z
      exact mul_comm _ _
    apply Integrable.mono'
      (show Integrable (fun z : Space n × Space n => k z.2 * ‖g (z.1-z.2)‖ +
        k z.2 * ‖g z.1‖) (volume.prod volume) from by
        exact i1.add i2)
    · have hm : Measurable (fun p : Space n × Space n => ‖g (p.1 - p.2) - g p.1‖) := by fun_prop
      exact (((peakKernel_measurable R m).comp measurable_snd).mul hm).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      have hk0 := peakKernel_nonneg hR m p.2
      change ‖k p.2 * ‖g (p.1-p.2) - g p.1‖‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg hk0 (norm_nonneg _)), ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hk0
  have hi : Integrable (fun p : Space n × Space n => k p.2 • g (p.1-p.2))
      (volume.prod volume) :=
    hk.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg
  have hconv : Integrable (peakConvolve R m g) := hi.integral_prod_left
  calc
    (∫ x, ‖peakConvolve R m g x - g x‖) ≤ ∫ x, ∫ z, H x z := by
      refine integral_mono_ae (hconv.sub hg).norm hH.integral_prod_left ?_
      filter_upwards [hi.prod_right_ae] with x hx
      have hconst : Integrable (fun z => k z • g x) := hk.smul_const _
      have hm : (∫ z, k z • g x) = g x := by
        rw [integral_smul_const, integral_peakKernel hR m, one_smul]
      rw [← hm, peakConvolve, ← integral_sub hx hconst]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      filter_upwards with z
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (peakKernel_nonneg hR m z)]
    _ = ∫ z, ∫ x, H x z := integral_integral_swap hH
    _ = ∫ z, peakKernel R m z * D z := by
      simp_rw [H, D, k, integral_const_mul]

end SobolevAlgebra

namespace SobolevAlgebra

open Metric

variable {n : ℕ}

theorem peakConvolve_uniform {R : ℝ} (hR : 0 < R) {g : Space n → ℂ}
    (hg : Continuous g) (hK : HasCompactSupport g) :
    TendstoUniformly (fun m => peakConvolve R m g) g atTop := by
  rw [tendstoUniformly_iff]
  intro ε hε
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuous hg
  let M := 2 * max C 0
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (hK.uniformContinuous_of_continuous hg) (ε/2) (by positivity)
  let W : Space n → ℝ := (ball (0 : Space n) δ)ᶜ.indicator (fun _ => 1)
  have hW0 : W 0 = 0 :=
    indicator_of_notMem (notMem_compl_iff.mpr (mem_ball_self (x := (0 : Space n)) hδ)) _
  have hWc : ContinuousAt W 0 := by
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Space n) hδ] with z hz
    exact indicator_of_notMem (notMem_compl_iff.mpr hz) _
  have hWmeas : Measurable W := measurable_const.indicator measurableSet_ball.compl
  have hWint : IntegrableOn W (closedBall 0 R) := by
    have h₁ : IntegrableOn (fun _ : Space n => (1 : ℝ)) (closedBall 0 R) :=
      integrableOn_const (isCompact_closedBall _ _).measure_ne_top
    apply Integrable.mono' h₁
      hWmeas.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ ball (0 : Space n) δ <;> simp [W, hz]
  have ht := peak_tendsto hR hWint hWc
  rw [hW0] at ht
  have ht' : Tendsto (fun m => M * ∫ z, peakKernel R m z * W z) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun m => ∫ z, peakKernel R m z * W z) atTop (𝓝 0) := by
      convert ht using 1
      funext m
      simp only [peakKernel, ← indicator_mul_left, integral_indicator measurableSet_closedBall,
        smul_eq_mul, mul_assoc, integral_const_mul]
    simpa using ht0.const_mul M
  filter_upwards [(tendsto_order.1 ht').2 (ε/2) (by positivity)] with m hm
  intro x
  let k : Space n → ℝ := peakKernel R m
  have hk0 (z : Space n) : 0 ≤ k z := peakKernel_nonneg hR m z
  have hk : Integrable k := peakKernel_integrable R m
  have hkmeas : Measurable k := peakKernel_measurable R m
  have hgf : Integrable (fun z => k z • g (x-z)) := by
    apply Integrable.mono' (hk.const_mul (max C 0)) (by fun_prop)
    refine Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_of_nonneg (hk0 z), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (hk0 z)
  have hconst : Integrable (fun z => k z • g x) := hk.smul_const _
  have hmass : (∫ z, k z • g x) = g x := by
    rw [integral_smul_const, integral_peakKernel hR m, one_smul]
  have hkw : Integrable (fun z => k z * W z) := by
    apply Integrable.mono' hk (hkmeas.mul hWmeas).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      by_cases hz : z ∈ ball (0 : Space n) δ <;> simp [W, hz, Real.norm_of_nonneg (hk0 z), hk0 z]
  have hB : Integrable (fun z => (ε/2) * k z + M * (k z * W z)) :=
    (hk.const_mul (ε/2)).add (hkw.const_mul M)
  rw [dist_comm, dist_eq_norm]
  change ‖(∫ z, k z • g (x-z)) - g x‖ < ε
  rw [← hmass, ← integral_sub hgf hconst]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  calc
    (∫ z, ‖k z • g (x-z) - k z • g x‖) ≤ ∫ z, (ε/2) * k z + M * (k z * W z) := by
      apply integral_mono (hgf.sub hconst).norm hB
      intro z
      change ‖k z • g (x-z) - k z • g x‖ ≤ (ε/2) * k z + M * (k z * W z)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hk0 z)]
      by_cases hz : z ∈ ball (0 : Space n) δ
      · have hd : dist (x-z) x < δ := by
          rw [dist_eq_norm, show x-z-x = -z by abel, norm_neg]
          simpa only [mem_ball, dist_zero_right] using hz
        have hh : ‖g (x-z) - g x‖ < ε/2 := by simpa only [dist_eq_norm] using hmod hd
        simp only [W, indicator_of_notMem (notMem_compl_iff.mpr hz), mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left hh.le (hk0 z)]
      · have hB' : ‖g (x-z) - g x‖ ≤ M :=
          (norm_sub_le _ _).trans (by dsimp [M]; linarith [hC (x-z), hC x, le_max_left C 0])
        have hh := mul_le_mul_of_nonneg_left hB' (hk0 z)
        simp only [W, indicator_of_mem (mem_compl hz), mul_one]
        nlinarith [mul_nonneg (half_pos hε).le (hk0 z)]
    _ = ε/2 + M * ∫ z, k z * W z := by
      rw [integral_add (hk.const_mul (ε/2)) (hkw.const_mul M), integral_const_mul,
        integral_const_mul, integral_peakKernel hR m, mul_one]
    _ < ε := by linarith

end SobolevAlgebra

namespace SobolevAlgebra

variable {n : ℕ}

noncomputable def pairEval (p : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (x y : Space n) : ℂ :=
  p.eval (Sum.elim (fun i => (x i : ℂ)) (fun i => (y i : ℂ)))

private theorem pairEval_continuous (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (x : Space n) :
    Continuous (pairEval p x) := by
  change Continuous (fun y : Space n =>
    MvPolynomial.eval (Sum.elim (fun i => (x i : ℂ)) (fun i => (y i : ℂ))) p)
  simp only [MvPolynomial.eval_eq']
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  cases i with
  | inl i =>
    simpa only [Sum.elim_inl] using
      (continuous_const : Continuous (fun _ : Space n => (x i : ℂ) ^ j (Sum.inl i)))
  | inr i =>
    have hi : Continuous (fun y : Space n => (y i : ℂ)) :=
      Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact hi.pow _

private theorem integrableOn_mul_continuous {S : Set (Space n)} (hS : IsCompact S)
    {f g : Space n → ℂ} (hf : IntegrableOn f S) (hg : Continuous g) :
    IntegrableOn (fun y => f y * g y) S := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  apply Integrable.mono' (hf.norm.mul_const C) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
  change ‖f y * g y‖ ≤ ‖f y‖ * C
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)

theorem integral_pairEval_is_poly {S : Set (Space n)} (hS : IsCompact S)
    {f : Space n → ℂ} (hf : IntegrableOn f S) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x, eval q x = ∫ y in S, f y * pairEval p x y := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    let f₁ (y : Space n) : ℂ := f y * (c * ∏ i : Fin n, (y i : ℂ) ^ u (Sum.inr i))
    let A := ∫ y in S, f₁ y
    refine ⟨MvPolynomial.C A * ∏ i : Fin n, MvPolynomial.X i ^ u (Sum.inl i), ?_⟩
    intro x
    have hmono (v : Fin n ⊕ Fin n → ℂ) :
        MvPolynomial.eval v (MvPolynomial.monomial u c) =
        c * ∏ j : Fin n ⊕ Fin n, v j ^ u j := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      congr 1
      exact Finset.prod_subset (Finset.subset_univ _) (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero])
    simp_rw [eval, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod,
      MvPolynomial.eval_pow, MvPolynomial.eval_X, pairEval, hmono, Fintype.prod_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    rw [← integral_mul_const]
    apply setIntegral_congr_fun hS.measurableSet
    intro y _
    unfold f₁
    ring
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', fun x => ?_⟩
    have H1 := integrableOn_mul_continuous hS hf (pairEval_continuous p x)
    have H2 := integrableOn_mul_continuous hS hf (pairEval_continuous q x)
    calc
      eval (p' + q') x = eval p' x + eval q' x := MvPolynomial.eval_add
      _ = (∫ y in S, f y * pairEval p x y) + (∫ y in S, f y * pairEval q x y) := by
        rw [hp', hq']
      _ = ∫ y in S, f y * pairEval (p + q) x y := by
        rw [← integral_add H1 H2]
        apply setIntegral_congr_fun hS.measurableSet
        intro y _
        simp only [pairEval, MvPolynomial.eval_add, mul_add]

end SobolevAlgebra

namespace SobolevAlgebra

open scoped Convolution

variable {n : ℕ}

noncomputable def smoothConvolve (φ : Space n → ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, φ (x-y) • f y

theorem coordDeriv_smoothConvolve {φ : Space n → ℝ} {f : Space n → ℂ}
    {g : Fin n → Space n → ℂ} (hf : Integrable f) (hfg : WeakJet univ f g)
    (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) (i : Fin n) (x : Space n) :
    coordDeriv (smoothConvolve φ f) i x = smoothConvolve φ (g i) x := by
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hd := hφK.hasFDerivAt_convolution_right L hf.locallyIntegrable (hφ.of_le (by simp)) x
  change fderiv ℝ (f ⋆[L, volume] φ) x (EuclideanSpace.single i 1) = _
  rw [hd.fderiv, convolution_precompR_apply L hf.locallyIntegrable
    (hφK.fderiv ℝ) (hφ.continuous_fderiv (by simp))]
  change (∫ y, coordDeriv φ i (x-y) • f y) = ∫ y, φ (x-y) • g i y
  let ψ (y : Space n) : ℝ := φ (x-y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψK : HasCompactSupport ψ := hφK.comp_homeomorph (Homeomorph.subLeft x)
  have heq := hfg i ψ hψ hψK (subset_univ _)
  simp only [setIntegral_univ] at heq
  have hdψ (y : Space n) : coordDeriv ψ i y = -coordDeriv φ i (x-y) := by
    have H1 := (hφ.differentiable (by simp) (x-y)).hasFDerivAt
    have H2 := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y)
    have H := (H1.comp y H2).fderiv
    change fderiv ℝ ψ y _ = _
    change fderiv ℝ ψ y = _ at H
    rw [H]
    simp [coordDeriv]
  simp_rw [hdψ, neg_smul, integral_neg, neg_inj] at heq
  exact heq

end SobolevAlgebra

namespace SobolevAlgebra

open Metric
open scoped Convolution

variable {n : ℕ}

noncomputable def peakPair (R : ℝ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  1 - MvPolynomial.C (((R ^ 2)⁻¹ : ℝ) : ℂ) *
    ∑ i : Fin n, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ^ 2

theorem pairEval_peakPair (R : ℝ) (x y : Space n) :
    pairEval (peakPair R) x y = (peakBase R (x-y) : ℂ) := by
  simp only [peakPair, pairEval, map_sub, map_one, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_sum, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    Sum.elim_inl, Sum.elim_inr, peakBase, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_inv, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum,
    Complex.ofReal_pow, PiLp.sub_apply]
  ring

private theorem smoothConvolve_eq_peakConvolve {R : ℝ} (m : ℕ) {φ : Space n → ℝ}
    {S : Set (Space n)} {g : Space n → ℂ} (hg : Function.support g ⊆ S)
    (hφ : ∀ z ∈ closedBall (0 : Space n) R,
      φ z = (peakMass (n := n) R m)⁻¹ * peakBase R z ^ m)
    (x : Space n) (hx : ∀ y ∈ S, x-y ∈ closedBall (0 : Space n) R) :
    smoothConvolve φ g x = peakConvolve R m g x := by
  rw [smoothConvolve, peakConvolve,
    ← integral_sub_left_eq_self (fun z => peakKernel R m z • g (x-z)) volume x]
  simp only [sub_sub_cancel]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ S
  · rw [hφ _ (hx y hy), peakKernel, indicator_of_mem (hx y hy)]
  · have hz : g y = 0 := Function.notMem_support.mp (fun hy' => hy (hg hy'))
    simp [hz]

private theorem exists_poly_peak_jet {K S : Set (Space n)} (hS : IsCompact S)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ} (hf : Integrable f)
    (hjets : WeakJet univ f g) (hfS : Function.support f ⊆ S) (hgS : ∀ i, Function.support (g i) ⊆ S)
    {R : ℝ} (hR : 0 < R)
    (hKR : ∀ x ∈ K, ∀ y ∈ S, ‖x-y‖ ≤ R-1) (m : ℕ) :
    ∃ q : MvPolynomial (Fin n) ℂ,
      EqOn (eval q) (peakConvolve R m f) K ∧
      ∀ i, EqOn (coordDeriv (eval q) i) (peakConvolve R m (g i)) K := by
  let b : ContDiffBump (0 : Space n) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR
      rIn_lt_rOut := by linarith }
  let φ (z : Space n) : ℝ := b z * ((peakMass (n := n) R m)⁻¹ * peakBase R z ^ m)
  have hφ : ContDiff ℝ ∞ φ := by
    have hb : ContDiff ℝ ∞ (b : Space n → ℝ) := b.contDiff
    have hn : ContDiff ℝ ∞ (fun z : Space n => ‖z‖ ^ 2) := ContDiff.norm_sq ℝ contDiff_id
    exact hb.mul (contDiff_const.mul ((contDiff_const.sub (hn.div_const (R^2))).pow m))
  have hφK : HasCompactSupport φ := b.hasCompactSupport.mul_right
  have hb_eq (z : Space n) (hz : z ∈ closedBall 0 R) :
      φ z = (peakMass (n := n) R m)⁻¹ * peakBase R z ^ m := by
    change b z * ((peakMass (n := n) R m)⁻¹ * peakBase R z ^ m) = _
    rw [b.one_of_mem_closedBall hz, one_mul]
  let p : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.C (((peakMass (n := n) R m)⁻¹ : ℝ) : ℂ) * peakPair R ^ m
  obtain ⟨q, hq⟩ := integral_pairEval_is_poly hS hf.integrableOn p
  have hp {x : Space n} (hx : ∀ y ∈ S, x-y ∈ closedBall 0 R) :
      eval q x = smoothConvolve φ f x := by
    rw [hq, smoothConvolve, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (f := fun y => φ (x-y) • f y) (fun y hy => by
        have hz : f y = 0 := Function.notMem_support.mp (fun hy' => hy (hfS hy'))
        simp [hz])]
    apply setIntegral_congr_fun hS.measurableSet
    intro y hy
    change f y * pairEval p x y = φ (x-y) • f y
    rw [hb_eq _ (hx y hy)]
    have he : pairEval p x y = (((peakMass (n := n) R m)⁻¹ * peakBase R (x-y)^m : ℝ) : ℂ) := by
      unfold p pairEval
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow]
      change _ * pairEval (peakPair R) x y ^ m = _
      rw [pairEval_peakPair, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [he, Complex.real_smul]
    ring
  have hnear (x : Space n) (hx : x ∈ K) : eval q =ᶠ[𝓝 x] smoothConvolve φ f := by
    filter_upwards [ball_mem_nhds x (by norm_num : 0 < (1 : ℝ))] with x' hx'
    apply hp
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    have hl : ‖x'-x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hx'
    calc
      ‖x'-y‖ = ‖(x'-x)+(x-y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x'-x‖ + ‖x-y‖ := norm_add_le _ _
      _ ≤ R := by linarith [hKR x hx y hy]
  have hxR (x : Space n) (hx : x ∈ K) (y : Space n) (hy : y ∈ S) :
      x-y ∈ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right]
    linarith [hKR x hx y hy]
  refine ⟨q, fun x hx => ?_, fun i x hx => ?_⟩
  · rw [hp (hxR x hx), smoothConvolve_eq_peakConvolve m hfS hb_eq x (hxR x hx)]
  · rw [coordDeriv, (hnear x hx).fderiv_eq]
    change coordDeriv (smoothConvolve φ f) i x = _
    rw [coordDeriv_smoothConvolve hf hjets hφ hφK,
      smoothConvolve_eq_peakConvolve m (hgS i) hb_eq x (hxR x hx)]

end SobolevAlgebra

namespace SobolevAlgebra

open Metric

variable {n : ℕ}

theorem polyApprox_of_compactJet {K S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ} (hfc : Continuous f) (hfK : HasCompactSupport f)
    (hfS : Function.support f ⊆ S) (hgS : ∀ i, Function.support (g i) ⊆ S)
    (hg : ∀ i, Integrable (g i)) (hgm : ∀ i, Measurable (g i))
    (hjets : WeakJet univ f g) : PolyApprox K f g := by
  intro ε hε
  obtain ⟨A, hA⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hS.isBounded.subset_closedBall 0
  let R := max A 0 + max B 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hKR (x : Space n) (hx : x ∈ K) (y : Space n) (hy : y ∈ S) : ‖x-y‖ ≤ R-1 := by
    have hx' : ‖x‖ ≤ A := by simpa only [mem_closedBall, dist_zero_right] using hA hx
    have hy' : ‖y‖ ≤ B := by simpa only [mem_closedBall, dist_zero_right] using hB hy
    exact (norm_sub_le _ _).trans (by dsimp [R]; linarith [le_max_left A 0, le_max_left B 0])
  have hu := tendstoUniformly_iff.mp (peakConvolve_uniform hR hfc hfK) ε hε
  have hL : ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
      (∫ x, ‖peakConvolve R m (g i) x - g i x‖) < ε := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_order.1 (peakConvolve_L1 hR (hg i) (hgm i))).2 ε hε
  obtain ⟨m, hm, hm'⟩ := (hu.and hL).exists
  obtain ⟨q, hq, hq'⟩ := exists_poly_peak_jet hS (hfc.integrable_of_hasCompactSupport hfK)
    hjets hfS hgS hR hKR m
  refine ⟨q, ?_, ?_⟩
  · intro x hx
    rw [hq hx, ← dist_eq_norm, dist_comm]
    exact hm x
  · intro i
    have hi : Integrable (peakConvolve R m (g i)) := by
      exact ((peakKernel_integrable R m).convolution_integrand
        (ContinuousLinearMap.lsmul ℝ ℝ) (hg i)).integral_prod_left
    calc
      (∫ x in K, ‖coordDeriv (eval q) i x - g i x‖)
        = ∫ x in K, ‖peakConvolve R m (g i) x - g i x‖ := by
          apply setIntegral_congr_fun hK.measurableSet
          intro x hx
          change ‖coordDeriv (eval q) i x - g i x‖ = _
          rw [hq' i hx]
      _ ≤ ∫ x, ‖peakConvolve R m (g i) x - g i x‖ :=
        setIntegral_le_integral (hi.sub (hg i)).norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ < ε := hm' i

end SobolevAlgebra

namespace SobolevAlgebra

variable {n : ℕ}

private theorem derivative_support_subset {φ : Space n → ℝ} (i : Fin n) :
    Function.support (coordDeriv φ i) ⊆ tsupport φ :=
  subset_closure.trans (tsupport_fderiv_apply_subset ℝ _)

private theorem weakJet_iff_global {U : Set (Space n)} {f : Space n → ℂ}
    {g : Fin n → Space n → ℂ} :
    WeakJet U f g ↔ ∀ i (φ : Space n → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, coordDeriv φ i x • f x) = -(∫ x, φ x • g i x) := by
  simp only [WeakJet]
  constructor <;> intro h i φ hs hc hU <;>
    specialize h i φ hs hc hU
  · rw [integral_test_restrict ((derivative_support_subset i).trans hU),
      integral_test_restrict (subset_closure.trans hU)] at h
    exact h
  · rw [integral_test_restrict ((derivative_support_subset i).trans hU),
      integral_test_restrict (subset_closure.trans hU)]
    exact h

theorem WeakJet.affine {U : Set (Space n)} {f : Space n → ℂ}
    {g : Fin n → Space n → ℂ} (hjet : WeakJet U f g)
    {r : ℝ} (hr : 0 < r) (b : Space n) :
    WeakJet ((fun x => r • x + b) ⁻¹' U)
      (fun x => f (r • x + b)) (fun i x => r • g i (r • x + b)) := by
  apply weakJet_iff_global.mpr
  intro i φ hφ hcφ hsφ
  let e : Space n ≃ₜ Space n := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight b)
  have he (x : Space n) : e x = r • x + b := rfl
  have hei (y : Space n) : e.symm y = r⁻¹ • (y - b) := by
    apply e.injective
    rw [e.apply_symm_apply, he, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  let ψ : Space n → ℝ := φ ∘ e.symm
  have hcψ : HasCompactSupport ψ := hcφ.comp_homeomorph e.symm
  have hψeq (y : Space n) : ψ y = φ (r⁻¹ • (y - b)) := congrArg φ (hei y)
  have hψc : ContDiff ℝ ∞ ψ := by
    simp only [show ψ = fun y => φ (r⁻¹ • (y - b)) by funext y; exact hψeq y]
    exact hφ.comp (by fun_prop)
  have hsψ : tsupport ψ ⊆ U := by
    change tsupport (φ ∘ e.symm) ⊆ U
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have : r • e.symm y + b ∈ U := hsφ hy
    rwa [← he, e.apply_symm_apply] at this
  have hD (x : Space n) : coordDeriv φ i x = r • coordDeriv ψ i (e x) := by
    have hA : HasFDerivAt e (r • ContinuousLinearMap.id ℝ (Space n)) x := by
      change HasFDerivAt (fun y : Space n => r • y + b) _ x
      simpa only [Pi.smul_apply, id_eq] using
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r).add_const b
    have h' := (hψc.differentiable (by simp) (e x)).hasFDerivAt.comp x hA
    have hEq : ψ ∘ e = φ := by
      funext y
      simp [ψ]
    rw [hEq] at h'
    unfold coordDeriv
    rw [h'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  have hop (H : Space n → ℂ) :
      (∫ x, H (e x)) = (r ^ Module.finrank ℝ (Space n))⁻¹ • ∫ x, H x := by
    simp only [he]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun x => H (x + b)) r (hR := hr.le),
      integral_add_right_eq_self H]
  have hweak := weakJet_iff_global.mp hjet i ψ hψc hcψ hsψ
  have hL : (fun x => coordDeriv φ i x • f (r • x + b)) =
      fun x => r • (coordDeriv ψ i (e x) • f (e x)) := by
    funext x
    rw [hD, ← he, smul_assoc]
  have hR : (fun x => φ x • (r • g i (r • x + b))) =
      fun x => r • (ψ (e x) • g i (e x)) := by
    funext x
    have hψε : ψ (e x) = φ x := by simp [ψ]
    rw [hψε, he, smul_comm]
  rw [hL, hR, integral_smul, integral_smul,
    hop (fun x => coordDeriv ψ i x • f x), hop (fun x => ψ x • g i x),
    hweak, smul_neg, smul_neg]

end SobolevAlgebra

namespace SobolevAlgebra

variable {n : ℕ}

private theorem exists_cutoff {K V : Set (Space n)} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : Space n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨S, hS, hKS, hSV⟩ := exists_compact_between hK hV hKV
  obtain ⟨χ, h1, h0, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Space n)) (n := ⊤) hK.isClosed hKS
  have hs : tsupport (χ : Space n → ℝ) ⊆ S :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact (Function.mem_support.mp hx) (h0 x hn)) hS.isClosed
  exact ⟨χ, contMDiff_iff_contDiff.mp χ.contMDiff,
    HasCompactSupport.of_support_subset_isCompact hS (subset_closure.trans hs),
    hs.trans hSV, fun x hx => h1.filter_mono (nhds_le_nhdsSet hx)⟩

theorem WeakJet.cutoff {V : Set (Space n)} {f : Space n → ℂ}
    {g : Fin n → Space n → ℂ} (hjet : WeakJet V f g)
    {χ : Space n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ V) (hf : ContinuousOn f V)
    (hg : ∀ i, IntegrableOn (g i) V) :
    WeakJet univ (fun x => χ x • f x)
      (fun i x => χ x • g i x + coordDeriv χ i x • f x) := by
  apply weakJet_iff_global.mpr
  intro i φ hφ hcφ _
  have hχ' : Continuous (coordDeriv χ i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ' : Continuous (coordDeriv φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : Function.support χ ⊆ tsupport χ := subset_closure
  have hs' := derivative_support_subset (φ := χ) i
  have hfS : IntegrableOn f (tsupport χ) :=
    (hf.mono hsχ).integrableOn_compact hcχ.isCompact
  have hA : Integrable (fun x => χ x • g i x) :=
    integrable_smul_test hcχ.isCompact hχ.continuous hs
      ((hg i).mono_set hsχ)
  have hB : Integrable (fun x => coordDeriv χ i x • f x) :=
    integrable_smul_test hcχ.isCompact hχ' hs' hfS
  have hψ : ContDiff ℝ ∞ (φ * χ) := hφ.mul hχ
  have hsψ : tsupport (φ * χ) ⊆ tsupport χ := tsupport_mul_subset_right
  have hcψ : HasCompactSupport (φ * χ) :=
    HasCompactSupport.of_support_subset_isCompact hcχ.isCompact (subset_closure.trans hsψ)
  have h := weakJet_iff_global.mp hjet i (φ * χ) hψ hcψ (hsψ.trans hsχ)
  have hD (x : Space n) : coordDeriv (φ * χ) i x =
      φ x * coordDeriv χ i x + χ x * coordDeriv φ i x := by
    have h' := (hφ.differentiable (by simp) x).hasFDerivAt.mul
      (hχ.differentiable (by simp) x).hasFDerivAt
    unfold coordDeriv
    rw [h'.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hL : (fun x => coordDeriv (φ * χ) i x • f x) =
      fun x => φ x • (coordDeriv χ i x • f x) + coordDeriv φ i x • (χ x • f x) := by
    funext x
    rw [hD, add_smul, mul_smul, mul_comm (χ x), mul_smul]
  have hR : (fun x => (φ * χ) x • g i x) =
      fun x => φ x • (χ x • g i x) := by
    funext x
    exact mul_smul _ _ _
  have hiA : Integrable (fun x => φ x • (χ x • g i x)) :=
    integrable_smul_test hcφ.isCompact hφ.continuous subset_closure
      hA.integrableOn
  have hiB : Integrable (fun x => φ x • (coordDeriv χ i x • f x)) :=
    integrable_smul_test hcφ.isCompact hφ.continuous subset_closure
      hB.integrableOn
  have hiF : Integrable (fun x => χ x • f x) :=
    integrable_smul_test hcχ.isCompact hχ.continuous hs hfS
  have hiC : Integrable (fun x => coordDeriv φ i x • (χ x • f x)) :=
    integrable_smul_test hcφ.isCompact hφ' (derivative_support_subset i) hiF.integrableOn
  rw [hL, integral_add hiB hiC, hR] at h
  simp only [smul_add]
  rw [integral_add hiA hiB]
  have hz : ((∫ x, φ x • (coordDeriv χ i x • f x)) +
      (∫ x, coordDeriv φ i x • (χ x • f x))) +
      (∫ x, φ x • (χ x • g i x)) = 0 := by rw [h, neg_add_cancel]
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_assoc, add_left_comm, add_comm] using hz

theorem polyApprox_of_interior {K V : Set (Space n)} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : ContinuousOn f V) (hfm : Measurable f)
    (hg : ∀ i, IntegrableOn (g i) V) (hgm : ∀ i, Measurable (g i))
    (hjet : WeakJet V f g) :
    PolyApprox K f g := by
  obtain ⟨χ, hχ, hcχ, hsχ, hχK⟩ := exists_cutoff hK hV hKV
  let F : Space n → ℂ := fun x => χ x • f x
  let G : Fin n → Space n → ℂ := fun i x => χ x • g i x + coordDeriv χ i x • f x
  have hχ' (i : Fin n) : Continuous (coordDeriv χ i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF : EqOn F f K := by
    intro x hx
    show χ x • f x = f x
    rw [(hχK x hx).eq_of_nhds, one_smul]
  have hG (i : Fin n) : EqOn (G i) (g i) K := by
    intro x hx
    have hd : coordDeriv χ i x = 0 := by
      unfold coordDeriv
      rw [(hχK x hx).fderiv_eq]
      simp
    show χ x • g i x + coordDeriv χ i x • f x = g i x
    rw [(hχK x hx).eq_of_nhds, one_smul, hd, zero_smul, add_zero]
  have hFS : Function.support F ⊆ tsupport χ := by
    intro x hx
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    exact (Function.mem_support.mp hx) (show χ x • f x = 0 by rw [hz, zero_smul])
  have hGS (i : Fin n) : Function.support (G i) ⊆ tsupport χ := by
    intro x hx
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    have hz' := Function.notMem_support.mp (fun hh => hn (derivative_support_subset i hh))
    exact (Function.mem_support.mp hx)
      (show χ x • g i x + coordDeriv χ i x • f x = 0 by rw [hz, hz', zero_smul, zero_smul, add_zero])
  have hfc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ V
    · exact hχ.continuous.continuousAt.smul (hf.continuousAt (hV.mem_nhds hx))
    · have hxo : x ∈ (tsupport χ)ᶜ := fun hh => hx (hsχ hh)
      have hz : F =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxo] with y hy
        exact Function.notMem_support.mp (fun hm => hy (hFS hm))
      exact continuousAt_const.congr hz.symm
  have hgc (i : Fin n) : Integrable (G i) := by
    apply Integrable.add
    · exact integrable_smul_test hcχ.isCompact hχ.continuous subset_closure
        ((hg i).mono_set hsχ)
    · exact integrable_smul_test hcχ.isCompact (hχ' i) (derivative_support_subset i)
        ((hf.mono hsχ).integrableOn_compact hcχ.isCompact)
  have hGm (i : Fin n) : Measurable (G i) :=
    (hχ.continuous.measurable.smul (hgm i)).add ((hχ' i).measurable.smul hfm)
  have happ := polyApprox_of_compactJet hK hcχ.isCompact hfc
    (HasCompactSupport.of_support_subset_isCompact hcχ.isCompact hFS)
    hFS hGS hgc hGm (WeakJet.cutoff hjet hχ hcχ hsχ hf hg)
  intro ε hε
  obtain ⟨p, hp, hp'⟩ := happ ε hε
  refine ⟨p, fun x hx => by rw [← hF hx]; exact hp x hx, ?_⟩
  intro i
  convert hp' i using 1
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  exact congrArg (fun z => ‖coordDeriv (eval p) i x - z‖) (hG i hx).symm

end SobolevAlgebra

namespace SobolevAlgebra

open Metric

variable {n : ℕ}

private theorem affineScaledDifference_lt {g : Space n → ℂ} (hg : Integrable g)
    (a : Space n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 1, (∫ x, ‖r • g (r • x + (1 - r) • a) - g x‖) < ε := by
  let b : ℝ → Space n := fun r => (1 - r) • a
  have hb : Continuous b := by dsimp [b]; fun_prop
  have h₁ : ContinuousAt (fun r : ℝ =>
      ∫ x, ‖g (r • x + b r) - g x‖) 1 := by
    have ha : ContinuousAt (fun r : ℝ => (r, b r)) 1 :=
      continuous_id.continuousAt.prodMk hb.continuousAt
    let d : ℝ × Space n → ℝ := fun p => ∫ x, ‖g (p.1 • x + p.2) - g x‖
    have hd : ContinuousAt d (1, (0 : Space n)) := affineDifference_continuousAt hg
    have he : (fun r : ℝ => (r, b r)) 1 = (1, 0) := by simp [b]
    change ContinuousAt (d ∘ fun r : ℝ => (r, b r)) 1
    exact hd.comp_of_eq ha he
  have h₂ : ContinuousAt (fun r : ℝ => |r| * (∫ x, ‖g (r • x + b r) - g x‖) +
      |r - 1| * ∫ x, ‖g x‖) 1 :=
    (continuous_abs.continuousAt.mul h₁).add
      ((continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.mul continuousAt_const)
  have he : ∀ᶠ r : ℝ in 𝓝 1,
      |r| * (∫ x, ‖g (r • x + b r) - g x‖) + |r - 1| * (∫ x, ‖g x‖) < ε := by
    exact h₂.eventually (gt_mem_nhds (by simpa [b] using hε))
  have hr : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := lt_mem_nhds (by norm_num)
  filter_upwards [he, hr] with r hrε hr0
  have hgr : Integrable (fun x => g (r • x + b r)) := integrable_affine hg hr0.ne' _
  refine lt_of_le_of_lt ?_ hrε
  have hi : Integrable (fun x => |r| * ‖g (r • x + b r) - g x‖) :=
    (hgr.sub hg).norm.const_mul _
  have hj : Integrable (fun x => |r - 1| * ‖g x‖) := hg.norm.const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  apply integral_mono ((hgr.smul r).sub hg).norm (hi.add hj)
  intro x
  calc
    ‖r • g (r • x + b r) - g x‖ =
        ‖r • (g (r • x + b r) - g x) + (r - 1) • g x‖ := by
          congr 1
          rw [smul_sub, sub_smul, one_smul]
          abel
    _ ≤ |r| * ‖g (r • x + b r) - g x‖ + |r - 1| * ‖g x‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])

theorem polyApprox_of_weakJet {K : Set (Space n)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hKn : (interior K).Nonempty)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : ContinuousOn f K) (hfm : Measurable f)
    (hg : ∀ i, IntegrableOn (g i) K) (hgm : ∀ i, Measurable (g i))
    (hjet : WeakJet (interior K) f g) :
    PolyApprox K f g := by
  intro ε hε
  obtain ⟨a, ha⟩ := hKn
  let A : ℝ → Space n → Space n := fun r x => r • x + (1 - r) • a
  have hAK {r : ℝ} (h₁ : 0 < r) (h₂ : r < 1) : MapsTo (A r) K (interior K) := by
    intro x hx
    apply hconv.openSegment_interior_self_subset_interior ha hx
    simpa only [AffineMap.lineMap_apply_module, add_comm, A] using
      lineMap_mem_openSegment ℝ a x (show r ∈ Ioo (0 : ℝ) 1 from ⟨h₁,h₂⟩)
  let ψ : Fin n → Space n → ℂ := fun i => K.indicator (g i)
  have hψg (i : Fin n) : EqOn (ψ i) (g i) K := fun x hx => indicator_of_mem hx _
  have hψ (i : Fin n) : Integrable (ψ i) := (hg i).integrable_indicator hK.measurableSet
  have hψm (i : Fin n) : Measurable (ψ i) := (hgm i).indicator hK.measurableSet
  have hψjet : WeakJet (interior K) f ψ := by
    intro i φ hφ hcφ hsφ
    rw [hjet i φ hφ hcφ hsφ]
    congr 1
    exact setIntegral_congr_fun isOpen_interior.measurableSet fun x hx =>
      congrArg (φ x • ·) (hψg i (interior_subset hx)).symm
  have he := (Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf))
    (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hd⟩ := he
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall a
  have hc : ∀ᶠ r : ℝ in 𝓝 1, |1 - r| * max C 0 < δ := by
    have hh : ContinuousAt (fun r : ℝ => |1 - r| * max C 0) 1 := by fun_prop
    exact hh.eventually (gt_mem_nhds (by simpa using hδ))
  have hL : ∀ᶠ r : ℝ in 𝓝 1, ∀ i : Fin n,
      (∫ x, ‖r • ψ i (A r x) - ψ i x‖) < ε / 2 :=
    eventually_all.mpr fun i => affineScaledDifference_lt (hψ i) a (by positivity)
  have hr0 : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := lt_mem_nhds (by norm_num)
  have hr1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  obtain ⟨r, ⟨hrc, hrL⟩, hr0', hr1'⟩ :=
    (((hc.and hL).filter_mono nhdsWithin_le_nhds).and
      ((hr0.filter_mono nhdsWithin_le_nhds).and hr1)).exists
  let V := A r ⁻¹' interior K
  have hA : Continuous (A r) := by dsimp [A]; fun_prop
  have hV : IsOpen V := isOpen_interior.preimage hA
  have hKV : K ⊆ V := hAK hr0' hr1'
  let F : Space n → ℂ := f ∘ A r
  let G : Fin n → Space n → ℂ := fun i x => r • ψ i (A r x)
  have hG (i : Fin n) : Integrable (G i) :=
    (integrable_affine (hψ i) hr0'.ne' ((1 - r) • a)).smul r
  have hp := polyApprox_of_interior hK hV hKV
    (f := F) (g := G)
    (hf.comp hA.continuousOn (fun x hx => interior_subset hx))
    (hfm.comp hA.measurable) (fun i => (hG i).integrableOn)
    (fun i => ((hψm i).comp hA.measurable).const_smul r)
    (WeakJet.affine hψjet hr0' ((1 - r) • a))
  obtain ⟨p, hpF, hpG⟩ := hp (ε / 2) (by positivity)
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    have hxd : dist (A r x) x < δ := by
      have heq : A r x - x = (1 - r) • (a - x) := by dsimp [A]; module
      rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs]
      have hxb : ‖a - x‖ ≤ C := by simpa only [mem_closedBall, dist_comm x, dist_eq_norm] using hC hx
      exact (mul_le_mul_of_nonneg_left (hxb.trans (le_max_left _ _)) (abs_nonneg _)).trans_lt hrc
    have hfclose : ‖F x - f x‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hd (A r x) (interior_subset (hKV hx)) x hx hxd
    have htri : ‖eval p x - f x‖ ≤ ‖eval p x - F x‖ + ‖F x - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [hpF x hx]
  · intro i
    have hgc : IntegrableOn (fun x => ‖G i x - g i x‖) K :=
      ((hG i).integrableOn.sub (hg i)).norm
    have hdist : (∫ x in K, ‖G i x - g i x‖) < ε / 2 := by
      calc
        (∫ x in K, ‖G i x - g i x‖)
            = ∫ x in K, ‖G i x - ψ i x‖ := by
                apply setIntegral_congr_fun hK.measurableSet
                intro x hx
                change ‖G i x - g i x‖ = ‖G i x - ψ i x‖
                rw [hψg i hx]
        _ ≤ ∫ x, ‖G i x - ψ i x‖ :=
          setIntegral_le_integral ((hG i).sub (hψ i)).norm
            (Eventually.of_forall fun _ => norm_nonneg _)
        _ < ε / 2 := hrL i
    have hpc : IntegrableOn (coordDeriv (eval p) i) K :=
      ((contDiff_eval p).continuous_fderiv (by simp)).clm_apply continuous_const
        |>.continuousOn.integrableOn_compact hK
    have hpg : IntegrableOn (fun x => ‖coordDeriv (eval p) i x - G i x‖) K :=
      (hpc.sub (hG i).integrableOn).norm
    have ht : (∫ x in K, ‖coordDeriv (eval p) i x - g i x‖) ≤
        (∫ x in K, ‖coordDeriv (eval p) i x - G i x‖) + (∫ x in K, ‖G i x - g i x‖) := by
      rw [← integral_add hpg hgc]
      exact integral_mono (hpc.sub (hg i)).norm (hpg.add hgc) fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith [hpG i]

end SobolevAlgebra

namespace SobolevAlgebra

variable {n : ℕ}

theorem weakJet_of_polyApprox {K : Set (Space n)} (hK : IsCompact K)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : ContinuousOn f K) (hg : ∀ i, IntegrableOn (g i) K)
    (ha : PolyApprox K f g) :
    WeakJet (interior K) f g := by
  intro i φ hφ hcφ hsφ
  let dφ := coordDeriv φ i
  have hs : Function.support φ ⊆ interior K := subset_closure.trans hsφ
  have hds : Function.support dφ ⊆ interior K := (derivative_support_subset i).trans hsφ
  have hdc : Continuous dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  change (∫ x in interior K, dφ x • f x) = -(∫ x in interior K, φ x • g i x)
  rw [integral_test_restrict hds, integral_test_restrict hs,
    ← integral_test_restrict (hds.trans interior_subset),
    ← integral_test_restrict (hs.trans interior_subset)]
  apply eq_neg_of_add_eq_zero_left
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hdc.continuousOn
  let v := (volume : Measure (Space n)).real K
  let B := max D 0 * v + max C 0
  have hV : 0 ≤ v := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (mul_nonneg (le_max_right _ _) hV) (le_max_right _ _)
  have hz (ε : ℝ) (hε : 0 < ε) :
      ‖(∫ x in K, dφ x • f x) + (∫ x in K, φ x • g i x)‖ ≤ B * ε := by
    obtain ⟨p, hp, hp'⟩ := ha ε hε
    let P := coordDeriv (eval p) i
    have hp0 := weakJet_of_smooth (contDiff_eval p) K i φ hφ hcφ (hsφ.trans interior_subset)
    change (∫ x in K, dφ x • eval p x) = -(∫ x in K, φ x • P x) at hp0
    have hpI : IntegrableOn (eval p) K := (contDiff_eval p).continuous.continuousOn.integrableOn_compact hK
    have hPI : IntegrableOn P K :=
      (((contDiff_eval p).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        |>.integrableOn_compact hK
    have hfI : IntegrableOn f K := hf.integrableOn_compact hK
    have hdi {z : Space n → ℂ} (hi : IntegrableOn z K) :
        IntegrableOn (fun x => dφ x • z x) K :=
      (integrable_smul_test hK hdc (hds.trans interior_subset) hi).integrableOn
    have hvi {z : Space n → ℂ} (hi : IntegrableOn z K) :
        IntegrableOn (fun x => φ x • z x) K :=
      (integrable_smul_test hK hφ.continuous (hs.trans interior_subset) hi).integrableOn
    have hsplit : (∫ x in K, dφ x • f x) + (∫ x in K, φ x • g i x) =
        (∫ x in K, dφ x • (f x - eval p x)) + (∫ x in K, φ x • (g i x - P x)) := by
      simp only [smul_sub]
      rw [integral_sub (hdi hfI) (hdi hpI), integral_sub (hvi (hg i)) (hvi hPI), hp0]
      abel
    have hE₁ : ‖∫ x in K, dφ x • (f x - eval p x)‖ ≤ max D 0 * ε * v := by
      let : IsFiniteMeasure ((volume : Measure (Space n)).restrict K) := ⟨by simp [hK.measure_lt_top]⟩
      apply (norm_integral_le_of_norm_le_const (C := max D 0 * ε) ?_).trans_eq
      · rw [measureReal_restrict_apply_univ]
      · filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
        change ‖dφ x • (f x - eval p x)‖ ≤ _
        rw [norm_smul, norm_sub_rev]
        exact mul_le_mul ((hD x hx).trans (le_max_left _ _)) (hp x hx).le
          (norm_nonneg _) (le_max_right _ _)
    have hE₂ : ‖∫ x in K, φ x • (g i x - P x)‖ ≤ max C 0 * ε := by
      have hh : IntegrableOn (fun x => max C 0 * ‖P x - g i x‖) K :=
        (hPI.sub (hg i)).norm.const_mul _
      apply (norm_integral_le_of_norm_le hh ?_).trans
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hp' i).le (le_max_right _ _)
      · filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with x hx
        change ‖φ x • (g i x - P x)‖ ≤ _
        rw [norm_smul, norm_sub_rev]
        exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hE₁ hE₂).trans_eq (by dsimp [B]; ring))
  apply norm_eq_zero.mp
  apply le_antisymm ?_ (norm_nonneg _)
  by_contra! hpos
  let L := ‖(∫ x in K, dφ x • f x) + (∫ x in K, φ x • g i x)‖
  change 0 < L at hpos
  have hL := hz (L / (B + 1)) (div_pos hpos (by linarith))
  have hBB : B * (L / (B + 1)) < L := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by linarith : 0 < B + 1)).2 (by nlinarith)
  exact (not_lt_of_ge hL) hBB

theorem polyApprox_iff_weakJet {n : ℕ} {K : Set (Space n)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hKn : (interior K).Nonempty)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : ContinuousOn f K) (hfm : Measurable f)
    (hg : ∀ i, IntegrableOn (g i) K) (hgm : ∀ i, Measurable (g i)) :
    PolyApprox K f g ↔ WeakJet (interior K) f g :=
  ⟨weakJet_of_polyApprox hK hf hg, polyApprox_of_weakJet hK hconv hKn hf hfm hg hgm⟩

end SobolevAlgebra

namespace SobolevAlgebra

variable {n : ℕ}

theorem restrict_interior_eq {K : Set (Space n)} (hconv : Convex ℝ K) :
    (volume : Measure (Space n)).restrict (interior K) = volume.restrict K :=
  Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume))

theorem polyApprox_iff_weakJet_on {K : Set (Space n)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hKn : (interior K).Nonempty)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : ContinuousOn f K) (hg : ∀ i, IntegrableOn (g i) (interior K)) :
    PolyApprox K f g ↔ WeakJet (interior K) f g := by
  classical
  have hμ := restrict_interior_eq hconv
  have hgK : ∀ i, IntegrableOn (g i) K := fun i => by
    simpa only [IntegrableOn, hμ] using hg i
  refine ⟨weakJet_of_polyApprox hK hf hgK, ?_⟩
  intro hw
  let f₀ := K.indicator f
  let g₀ : Fin n → Space n → ℂ := fun i => (hgK i).aestronglyMeasurable.mk (g i)
  have hff : EqOn f₀ f K := fun x hx => indicator_of_mem hx _
  have hgg (i : Fin n) : g i =ᵐ[volume.restrict K] g₀ i :=
    (hgK i).aestronglyMeasurable.ae_eq_mk
  have hggU (i : Fin n) : g i =ᵐ[volume.restrict (interior K)] g₀ i := by
    rw [hμ]
    exact hgg i
  have hfm : Measurable f₀ :=
    ContinuousOn.measurable_piecewise hf continuous_const.continuousOn hK.measurableSet
  have hgm (i : Fin n) : Measurable (g₀ i) := (hgK i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw₀ : WeakJet (interior K) f₀ g₀ := by
    intro i φ hφ hcφ hsφ
    rw [show (∫ x in interior K, coordDeriv φ i x • f₀ x) =
        ∫ x in interior K, coordDeriv φ i x • f x from
      setIntegral_congr_fun isOpen_interior.measurableSet
        fun x hx => congrArg (coordDeriv φ i x • ·) (hff (interior_subset hx))]
    rw [hw i φ hφ hcφ hsφ]
    congr 1
    exact integral_congr_ae ((hggU i).mono fun x hx => congrArg (φ x • ·) hx)
  have h₀ := polyApprox_of_weakJet hK hconv hKn (hf.congr hff) hfm
    (fun i => (hgK i).congr (hgg i)) hgm hw₀
  intro ε hε
  obtain ⟨p,hf₀,hg₀⟩ := h₀ ε hε
  refine ⟨p, fun x hx => by simpa only [hff hx] using hf₀ x hx, ?_⟩
  intro i
  rw [show (∫ x in K, ‖coordDeriv (eval p) i x - g i x‖) =
      ∫ x in K, ‖coordDeriv (eval p) i x - g₀ i x‖ from
    integral_congr_ae ((hgg i).mono fun x hx =>
      congrArg (fun z => ‖coordDeriv (eval p) i x - z‖) hx)]
  exact hg₀ i

theorem polyApprox_iff_sumError {K : Set (Space n)} (hK : IsCompact K) (hKn : K.Nonempty)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ} (hf : ContinuousOn f K) :
    PolyApprox K f g ↔ ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial (Fin n) ℂ, sumError K f g p < ε := by
  classical
  have hcont (p : MvPolynomial (Fin n) ℂ) :
      ContinuousOn (fun x => ‖eval p x - f x‖) K :=
    ((contDiff_eval p).continuous.continuousOn.sub hf).norm
  have hnonneg (p : MvPolynomial (Fin n) ℂ) (i : Fin n) :
      0 ≤ ∫ x in K, ‖coordDeriv (eval p) i x - g i x‖ :=
    integral_nonneg fun _ => norm_nonneg _
  constructor
  · intro h ε hε
    let δ : ℝ := ε / (2 * (n + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨p, hp, hg⟩ := h δ hδ
    refine ⟨p, ?_⟩
    have hsup : sSup ((fun x => ‖eval p x - f x‖) '' K) ≤ δ :=
      csSup_le (hKn.image _) (by rintro _ ⟨x,hx,rfl⟩; exact (hp x hx).le)
    have hsum : (∑ i : Fin n, ∫ x in K, ‖coordDeriv (eval p) i x - g i x‖) ≤ n * δ := by
      calc
        _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => (hg i).le
        _ = _ := by simp
    have heq : δ + n * δ = ε / 2 := by
      dsimp [δ]
      field_simp
      ring
    exact (add_le_add hsup hsum).trans_lt (by rw [heq]; linarith)
  · intro h ε hε
    obtain ⟨p, hp⟩ := h ε hε
    have hb : BddAbove ((fun x => ‖eval p x - f x‖) '' K) :=
      (hK.image_of_continuousOn (hcont p)).bddAbove
    have hn : 0 ≤ sSup ((fun x => ‖eval p x - f x‖) '' K) := by
      obtain ⟨x,hx⟩ := hKn
      exact (norm_nonneg _).trans (le_csSup hb ⟨x,hx,rfl⟩)
    refine ⟨p, ?_, ?_⟩
    · intro x hx
      have hx' : ‖eval p x - f x‖ ≤ sSup ((fun x => ‖eval p x - f x‖) '' K) :=
        le_csSup hb ⟨x,hx,rfl⟩
      exact hx'.trans_lt (lt_of_le_of_lt (le_add_of_nonneg_right (Finset.sum_nonneg
        fun i _ => hnonneg p i)) hp)
    · intro i
      have hi : (∫ x in K, ‖coordDeriv (eval p) i x - g i x‖) ≤
          ∑ j : Fin n, ∫ x in K, ‖coordDeriv (eval p) j x - g j x‖ :=
        Finset.single_le_sum (f := fun j => ∫ x in K, ‖coordDeriv (eval p) j x - g j x‖)
          (fun j _ => hnonneg p j) (Finset.mem_univ i)
      exact hi.trans_lt (lt_of_le_of_lt (le_add_of_nonneg_left hn) hp)

/-- The graph of the weak gradient of a continuous function on a compact convex body
is exactly the closure of the polynomial gradient graph for the prescribed norm. -/
theorem sumError_iff_weakJet {K : Set (Space n)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hKn : (interior K).Nonempty)
    {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : ContinuousOn f K) (hg : ∀ i, IntegrableOn (g i) (interior K)) :
    (∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial (Fin n) ℂ, sumError K f g p < ε) ↔
      WeakJet (interior K) f g :=
  (polyApprox_iff_sumError hK (hKn.mono interior_subset) hf).symm.trans
    (polyApprox_iff_weakJet_on hK hconv hKn hf hg)

end SobolevAlgebra


namespace SobolevAlgebra

variable {n : ℕ}

theorem WeakJet.unique {U : Set (Space n)} (hU : IsOpen U)
    {f : Space n → ℂ} {g k : Fin n → Space n → ℂ}
    (hg : WeakJet U f g) (hk : WeakJet U f k)
    (hgi : ∀ i, IntegrableOn (g i) U) (hki : ∀ i, IntegrableOn (k i) U)
    (i : Fin n) : g i =ᵐ[volume.restrict U] k i := by
  apply ae_restrict_iff' hU.measurableSet |>.mpr
  have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hgi i).locallyIntegrableOn.sub (hki i).locallyIntegrableOn)
  apply (h0 ?_).mono
  · intro x hx hxU
    exact sub_eq_zero.mp (hx hxU)
  · intro φ hs hc hφ
    rw [← integral_test_restrict (subset_closure.trans hφ)]
    have hF {v : Space n → ℂ} (hv : IntegrableOn v U) :
        IntegrableOn (fun x => φ x • v x) U :=
      (integrable_smul_test hc.isCompact hs.continuous subset_closure (hv.mono_set hφ)).integrableOn
    have hjg := hg i φ hs hc hφ
    have hjk := hk i φ hs hc hφ
    have he : (∫ x in U, φ x • g i x) = ∫ x in U, φ x • k i x :=
      neg_injective (hjg.symm.trans hjk)
    change (∫ x in U, φ x • (g i x - k i x)) = 0
    simp only [smul_sub]
    rw [integral_sub (hF (hgi i)) (hF (hki i)), he, sub_self]

private theorem integrable_mul_right_on {K : Set (Space n)} (hK : IsCompact K)
    {f g : Space n → ℂ} (hf : ContinuousOn f K) (hg : IntegrableOn g K) :
    IntegrableOn (fun x => f x * g x) K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  apply Integrable.mono' (hg.norm.const_mul C)
    ((hf.integrableOn_compact hK).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  change ‖f x * g x‖ ≤ C * ‖g x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private theorem coordDeriv_eval_mul (p q : MvPolynomial (Fin n) ℂ) (i : Fin n) (x : Space n) :
    coordDeriv (eval (p * q)) i x =
      eval p x * coordDeriv (eval q) i x + eval q x * coordDeriv (eval p) i x := by
  have hEq : eval (p * q) = eval p * eval q := by
    funext x
    exact MvPolynomial.eval_mul
  have h := ((contDiff_eval p).differentiable (by simp) x).hasFDerivAt.mul
    ((contDiff_eval q).differentiable (by simp) x).hasFDerivAt
  unfold coordDeriv
  rw [hEq, h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem integral_product_error {K : Set (Space n)} (hK : IsCompact K)
    {f p g q : Space n → ℂ} {A δ : ℝ}
    (hfc : ContinuousOn f K) (hpc : ContinuousOn p K)
    (hg : IntegrableOn g K) (hq : IntegrableOn q K)
    (hp : ∀ x ∈ K, ‖p x‖ ≤ A) (hpf : ∀ x ∈ K, ‖p x - f x‖ ≤ δ) :
    (∫ x in K, ‖p x * q x - f x * g x‖) ≤
      A * (∫ x in K, ‖q x - g x‖) + δ * (∫ x in K, ‖g x‖) := by
  have ht := (integrable_mul_right_on hK hpc hq).sub (integrable_mul_right_on hK hfc hg)
  have hi : IntegrableOn (fun x => A * ‖q x - g x‖) K := (hq.sub hg).norm.const_mul A
  have hj : IntegrableOn (fun x => δ * ‖g x‖) K := hg.norm.const_mul δ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_ae ht.norm (hi.add hj)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  change ‖p x * q x - f x * g x‖ ≤ A * ‖q x - g x‖ + δ * ‖g x‖
  calc
    ‖p x * q x - f x * g x‖ = ‖p x * (q x - g x) + (p x - f x) * g x‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hp x hx) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hpf x hx) (norm_nonneg _)))

theorem weakJet_mul_on {K : Set (Space n)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKn : (interior K).Nonempty) {f h : Space n → ℂ} {g k : Fin n → Space n → ℂ}
    (hf : ContinuousOn f K) (hh : ContinuousOn h K)
    (hg : ∀ i, IntegrableOn (g i) (interior K)) (hk : ∀ i, IntegrableOn (k i) (interior K))
    (hfg : WeakJet (interior K) f g) (hhk : WeakJet (interior K) h k) :
    (∀ i, IntegrableOn (fun x => f x * k i x + h x * g i x) (interior K)) ∧
    WeakJet (interior K) (fun x => f x * h x) (fun i x => f x * k i x + h x * g i x) := by
  classical
  have hμ := restrict_interior_eq hconv
  have hgK (i : Fin n) : IntegrableOn (g i) K := by simpa only [IntegrableOn, hμ] using hg i
  have hkK (i : Fin n) : IntegrableOn (k i) K := by simpa only [IntegrableOn, hμ] using hk i
  have hprod (i : Fin n) : IntegrableOn (fun x => f x * k i x + h x * g i x) K :=
    (integrable_mul_right_on hK hf (hkK i)).add (integrable_mul_right_on hK hh (hgK i))
  refine ⟨fun i => (hprod i).mono_set interior_subset, ?_⟩
  apply weakJet_of_polyApprox hK (hf.mul hh) hprod
  have hfA := (polyApprox_iff_weakJet_on hK hconv hKn hf hg).mpr hfg
  have hhA := (polyApprox_iff_weakJet_on hK hconv hKn hh hk).mpr hhk
  intro ε hε
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hh
  let A := max C 0 + max D 0 + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith [le_max_right C 0, le_max_right D 0]
  let M := ∑ i : Fin n, ((∫ x in K, ‖g i x‖) + (∫ x in K, ‖k i x‖))
  have hM0 (i : Fin n) : 0 ≤ (∫ x in K, ‖g i x‖) + (∫ x in K, ‖k i x‖) :=
    add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hM0 i
  have hMi (i : Fin n) : (∫ x in K, ‖g i x‖) + (∫ x in K, ‖k i x‖) ≤ M :=
    Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_univ i)
  let δ := min (1 : ℝ) (ε / (2 * (2 * A + M)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδε : (2 * A + M) * δ < ε := by
    have hAB : 0 < 2 * A + M := by linarith
    calc
      _ ≤ (2 * A + M) * (ε / (2 * (2 * A + M))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hAB.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  obtain ⟨p, hp, hp'⟩ := hfA δ hδ
  obtain ⟨q, hq, hq'⟩ := hhA δ hδ
  let fp := eval p
  let hqv := eval q
  have hfpc := (contDiff_eval p).continuous.continuousOn (s := K)
  have hhqc := (contDiff_eval q).continuous.continuousOn (s := K)
  have hfp (x : Space n) (hx : x ∈ K) : ‖fp x‖ ≤ A := by
    calc
      ‖fp x‖ ≤ ‖fp x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
      _ ≤ δ + C := add_le_add (hp x hx).le (hC x hx)
      _ ≤ A := by dsimp [A]; linarith [min_le_left (1 : ℝ) (ε / (2 * (2 * A + M))),
        le_max_left C 0, le_max_right D 0]
  have hhq (x : Space n) (hx : x ∈ K) : ‖hqv x‖ ≤ A := by
    calc
      ‖hqv x‖ ≤ ‖hqv x - h x‖ + ‖h x‖ := norm_le_norm_sub_add _ _
      _ ≤ δ + D := add_le_add (hq x hx).le (hD x hx)
      _ ≤ A := by dsimp [A]; linarith [min_le_left (1 : ℝ) (ε / (2 * (2 * A + M))),
        le_max_right C 0, le_max_left D 0]
  refine ⟨p*q, ?_, ?_⟩
  · intro x hx
    have hfbound : ‖f x‖ ≤ A := (hC x hx).trans (by dsimp [A]; linarith [le_max_left C 0, le_max_right D 0])
    have ht : ‖fp x * hqv x - f x * h x‖ ≤ 2 * A * δ := by
      calc
        ‖fp x * hqv x - f x * h x‖ = ‖(fp x - f x) * hqv x + f x * (hqv x - h x)‖ := by
          congr 1
          ring
        _ ≤ _ := (norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul]
          have h1 := mul_le_mul (hp x hx).le (hhq x hx) (norm_nonneg _) hδ.le
          have h2 := mul_le_mul hfbound (hq x hx).le (norm_nonneg _) (by linarith : 0 ≤ A)
          linarith)
    have heq : eval (p * q) x = fp x * hqv x := MvPolynomial.eval_mul
    rw [heq]
    exact (ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) hδ.le)).trans_lt hδε
  · intro i
    let P := coordDeriv fp i
    let Q := coordDeriv hqv i
    have hPi : IntegrableOn P K :=
      (((contDiff_eval p).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        |>.integrableOn_compact hK
    have hQi : IntegrableOn Q K :=
      (((contDiff_eval q).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        |>.integrableOn_compact hK
    have hleft := integral_product_error hK hf hfpc (hkK i) hQi
      hfp (fun x hx => (hp x hx).le)
    have hright := integral_product_error hK hh hhqc (hgK i) hPi
      hhq (fun x hx => (hq x hx).le)
    have hleftI := (integrable_mul_right_on hK hfpc hQi).sub (integrable_mul_right_on hK hf (hkK i))
    have hrightI := (integrable_mul_right_on hK hhqc hPi).sub (integrable_mul_right_on hK hh (hgK i))
    have hleftI' : IntegrableOn (fun x => ‖fp x * Q x - f x * k i x‖) K := hleftI.norm
    have hrightI' : IntegrableOn (fun x => ‖hqv x * P x - h x * g i x‖) K := hrightI.norm
    have htotalI : IntegrableOn
        (fun x => ‖(fp x * Q x + hqv x * P x) - (f x * k i x + h x * g i x)‖) K :=
      (((integrable_mul_right_on hK hfpc hQi).add
        (integrable_mul_right_on hK hhqc hPi)).sub (hprod i)).norm
    have hbound (x : Space n) : ‖(fp x * Q x + hqv x * P x) - (f x * k i x + h x * g i x)‖ ≤
        ‖fp x * Q x - f x * k i x‖ + ‖hqv x * P x - h x * g i x‖ := by
      have heq : (fp x * Q x + hqv x * P x) - (f x * k i x + h x * g i x) =
          (fp x * Q x - f x * k i x) + (hqv x * P x - h x * g i x) := by abel
      rw [heq]
      exact norm_add_le _ _
    have hhI := integral_mono htotalI (hleftI'.add hrightI') hbound
    change (∫ x in K, ‖(fp x * Q x + hqv x * P x) - (f x * k i x + h x * g i x)‖) ≤
      ∫ x in K, ‖fp x * Q x - f x * k i x‖ + ‖hqv x * P x - h x * g i x‖ at hhI
    rw [integral_add hleftI' hrightI'] at hhI
    simp only [coordDeriv_eval_mul]
    have hP := mul_le_mul_of_nonneg_left (hp' i).le (by linarith : 0 ≤ A)
    have hQ := mul_le_mul_of_nonneg_left (hq' i).le (by linarith : 0 ≤ A)
    have hG := mul_le_mul_of_nonneg_left (hMi i) hδ.le
    exact (hhI.trans (by dsimp [fp, hqv, P, Q] at *; nlinarith)).trans_lt hδε

end SobolevAlgebra

namespace SobolevAlgebra

open OMA.S_mo_385231

private theorem describes {n : ℕ} {K : Set (Space n)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hKn : (interior K).Nonempty) : DescribesCompletion K := by
  refine ⟨fun f g hf hg => sumError_iff_weakJet hK hconv hKn hf hg, ?_, ?_⟩
  · intro f g k hg hk hfg hfk i
    exact WeakJet.unique isOpen_interior hfg hfk hg hk i
  · intro f h g k hf hh hg hk hfg hhk
    exact weakJet_mul_on hK hconv hKn hf hh hg hk hfg hhk

private theorem unitCube_isCompact (n : ℕ) : IsCompact (unitCube n) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hset : unitCube n = e ⁻¹' (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) := by
    ext x
    change (∀ i, x i ∈ Icc (0 : ℝ) 1) ↔ ∀ i ∈ (univ : Set (Fin n)), x i ∈ Icc (0 : ℝ) 1
    simp only [mem_univ, forall_true_left]
  rw [hset]
  exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem unitCube_convex (n : ℕ) : Convex ℝ (unitCube n) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hset : unitCube n = e ⁻¹' (univ.pi fun _ : Fin n => Icc (0 : ℝ) 1) := by
    ext x
    change (∀ i, x i ∈ Icc (0 : ℝ) 1) ↔ ∀ i ∈ (univ : Set (Fin n)), x i ∈ Icc (0 : ℝ) 1
    simp only [mem_univ, forall_true_left]
  rw [hset]
  exact (convex_pi fun _ _ => convex_Icc (0 : ℝ) 1).linear_preimage e

private theorem unitCube_interior_nonempty (n : ℕ) : (interior (unitCube n)).Nonempty := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let U := e ⁻¹' (univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1)
  have hU : IsOpen U := (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).preimage e.continuous
  have hsub : U ⊆ unitCube n := by
    intro x hx i
    have hi : x i ∈ Ioo (0 : ℝ) 1 := hx i (mem_univ i)
    exact Ioo_subset_Icc_self hi
  have hUn : U.Nonempty := by
    refine ⟨e.symm (fun _ => (1 : ℝ)/2), ?_⟩
    change e (e.symm _) ∈ (univ.pi fun _ : Fin n => Ioo (0 : ℝ) 1)
    rw [e.apply_symm_apply]
    intro i _
    exact ⟨by norm_num, by norm_num⟩
  exact hUn.mono (interior_maximal hsub hU)

end SobolevAlgebra

open OMA.S_mo_385231

theorem OMA.solution : type_of% @OMA.S_mo_385231.main := by
  intro n
  constructor
  · exact SobolevAlgebra.describes (SobolevAlgebra.unitCube_isCompact n)
      (SobolevAlgebra.unitCube_convex n) (SobolevAlgebra.unitCube_interior_nonempty n)
  · apply SobolevAlgebra.describes (isCompact_closedBall _ _) (convex_closedBall _ _)
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
