import OMAReductions.R_mo_503733_R1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace LineGradients503733

open OMA.S_mo_503733 MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology

/-- A continuous field on a Euclidean line is the gradient of a globally C¹ function. -/
theorem continuous_primitive {g : Space 1 → Space 1} (hg : Continuous g) :
    ∃ φ : Space 1 → ℝ, ContDiff ℝ 1 φ ∧ ∀ x, gradient φ x = g x := by
  let l : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e (t : ℝ) : Space 1 := WithLp.toLp 2 (fun _ : Fin 1 => t)
  have he : Continuous e := (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    (continuous_pi fun _ => continuous_id)
  have hel (x : Space 1) : e (l x) = x := by
    apply (WithLp.equiv 2 (Fin 1 → ℝ)).injective
    funext j
    change x 0 = x j
    rw [Subsingleton.elim j 0]
  let k := l ∘ g ∘ e
  have hk : Continuous k := l.continuous.comp (hg.comp he)
  let F (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, k t
  have hDeriv (u : ℝ) : HasDerivAt F (k u) u :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun u => (hDeriv u).differentiableAt, by
      have h : deriv F = k := funext fun u => (hDeriv u).deriv
      rwa [h]⟩
  refine ⟨F ∘ l, hF.comp l.contDiff, fun x => ?_⟩
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  let D := (ContinuousLinearMap.id ℝ ℝ).smulRight (k (l x))
  have hD : HasFDerivAt F D (l x) := (hDeriv (l x)).hasFDerivAt
  have hEq : InnerProductSpace.toDual ℝ (Space 1) (g x) = D.comp l := by
    apply ContinuousLinearMap.ext
    intro y
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i : Fin 1, (y i) * star (g x i)) = y 0 * (g (e (l x)) 0)
    simp [Fin.sum_univ_one, hel, star_trivial]
  rw [hEq]
  exact hD.comp x l.hasFDerivAt

/-- Gradients of globally C¹ functions are dense in L² of every finite Borel measure on the line. -/
theorem dense_gradients (μ : Measure (Space 1)) [IsFiniteMeasure μ]
    (v : Space 1 → Space 1) (hv : MemLp v 2 μ) :
    ∃ φ : ℕ → Space 1 → ℝ, (∀ n, ContDiff ℝ 1 (φ n)) ∧
      Tendsto (fun n => ∫ x, ‖v x - gradient (φ n) x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hApprox (n : ℕ) : ∃ f : Space 1 → ℝ, ContDiff ℝ 1 f ∧
      (∫ x, ‖v x - gradient f x‖ ^ 2 ∂μ) ≤ δ n := by
    have hδ : 0 < δ n := by dsimp [δ]; positivity
    have hp : MemLp v (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hv
    obtain ⟨g, hg, _⟩ := hp.exists_boundedContinuous_integral_rpow_sub_le
      (by norm_num : (0 : ℝ) < 2) hδ
    obtain ⟨f, hf, he⟩ := continuous_primitive g.continuous
    refine ⟨f, hf, ?_⟩
    simpa only [he, Real.rpow_two] using hg
  choose φ hφ herr using hApprox
  refine ⟨φ, hφ, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => integral_nonneg (fun _ => sq_nonneg _)) herr

end LineGradients503733

open OMA.S_mo_503733 MeasureTheory LineGradients503733

theorem OMA.solution : OMA.R_mo_503733_R1.H1 := by
  intro Ω ρ v hρ hv
  letI : IsFiniteMeasure (densityMeasure Ω ρ) := isFiniteMeasure_withDensity_ofReal hρ.2
  obtain ⟨φ, hφ, hlim⟩ := dense_gradients (densityMeasure Ω ρ) v hv
  exact ⟨φ, fun n => (hφ n).contDiffOn, hlim⟩
