import OMAReductions.R_mo_108714_R2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

-- Step mo-108714.R2.H2: hypothesis H2 of reduction mo-108714.R2
-- Credit: @thehalvo
-- H2 := ∀ (n : ℕ) (ι : Type) (v : ι → Euclidean n),     (∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → ε ≤ dist (v i) (v j)) →     ∃ p : ℕ, Summable (fun i => (Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹ ^ p)

open OMA.S_mo_108714 MeasureTheory Metric

namespace SeparatedDecay

variable {E : Type} [NormedAddCommGroup E]

/- On a ball of radius at most one the ambient integrand controls the
weight at its center, with a factor independent of the center. -/
private lemma weight_le (p : ℕ) {x y : E} (h : dist y x ≤ 1) :
    (3 : ℝ)⁻¹ ^ p * (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ^ p ≤ (1 + ‖y‖)⁻¹ ^ p := by
  have h₁ : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])
  have h₂ : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have ht := dist_triangle y x 0
  rw [dist_zero_right, dist_zero_right] at ht
  rw [← mul_pow, ← mul_inv]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) p

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem decay (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type} (v : ι → E) {ε : ℝ} (hε : 0 < ε)
    (sep : ∀ i j, i ≠ j → ε ≤ dist (v i) (v j)) :
    ∃ p : ℕ, Summable (fun i => (Real.sqrt (1 + ‖v i‖ ^ 2))⁻¹ ^ p) := by
  let p := Module.finrank ℝ E + 1
  let f : E → ℝ := fun y => (1 + ‖y‖)⁻¹ ^ p
  have hf : Integrable f μ := by
    have hp : (Module.finrank ℝ E : ℝ) < (p : ℝ) := by simp [p]
    convert integrable_one_add_norm (μ := μ) hp using 1
    funext y
    dsimp only [f]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  let c := μ.real (ball (0 : E) r) * (3 : ℝ)⁻¹ ^ p
  have hc : 0 < c := by
    exact mul_pos (ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_ne_top)
      (by positivity)
  refine ⟨p, summable_of_sum_le (c := (∫ y, f y ∂μ) / c) (fun i => by positivity) ?_⟩
  intro s
  rw [le_div_iff₀' hc, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, ∫ y in ball (v i) r, f y ∂μ := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [c]
      rw [mul_assoc, ← μ.addHaar_real_ball_center (v i) r]
      exact setIntegral_ge_of_const_le measurableSet_ball measure_ball_ne_top
        (fun y hy => weight_le p ((mem_ball.mp hy).le.trans (min_le_right _ _)))
        hf.integrableOn
    _ = ∫ y in ⋃ i ∈ s, ball (v i) r, f y ∂μ := by
      symm
      refine integral_biUnion_finset s (s := fun i => ball (v i) r)
        (fun _ _ => measurableSet_ball) ?_ (fun _ _ => hf.integrableOn)
      intro i _ j _ hij
      have hr' : r ≤ ε / 2 := min_le_left _ _
      exact ball_disjoint_ball (by linarith [sep i j hij])
    _ ≤ ∫ y, f y ∂μ :=
      setIntegral_le_integral hf (ae_of_all μ (fun y => by dsimp [f]; positivity))

end SeparatedDecay

theorem OMA.solution : OMA.R_mo_108714_R2.H2 := by
  rintro n ι v ⟨ε, hε, sep⟩
  exact SeparatedDecay.decay volume v hε sep
