import InfoTheory.Solutions.PoissonCapacityProof.ConditionalEntropy
import InfoTheory.Solutions.PoissonCapacityProof.JitterDensity
import InfoTheory.Solutions.PoissonCapacityProof.JitterMoment

open Filter MeasureTheory Real
open scoped Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory.Problems.PoissonChannelDiscreteCapacity

lemma jitterWidth_eq_sqrtCountWidth (y : ℕ) : jitterWidth y = sqrtCountWidth y := by
  unfold jitterWidth sqrtCountWidth
  ring

/-- Conditional differential entropy in nats after spreading each count uniformly
over its variance-stabilized interval. -/
noncomputable def poissonJitterEntropy (x : ℝ) : ℝ :=
  Real.log 2 * (∑' y : ℕ, negPLogP (poissonTrans 0 x y)) +
    ∑' y : ℕ, poissonTrans 0 x y * Real.log (jitterWidth y)

lemma poisson_log_jitterWidth_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun y : ℕ ↦ poissonTrans 0 x y * Real.log (jitterWidth y)) := by
  simpa only [jitterWidth_eq_sqrtCountWidth] using poisson_log_sqrtCountWidth_summable hx

lemma poisson_jitter_entropy_tendsto :
    Tendsto poissonJitterEntropy atTop (𝓝 ((Real.log (2 * Real.pi) + 1) / 2)) := by
  have h := poisson_entropy_tendsto.add poisson_cell_log_width_tendsto
  rw [add_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
  unfold poissonJitterEntropy
  simp only [jitterWidth_eq_sqrtCountWidth]
  ring

lemma log_jitterWidth_lower (y : ℕ) : -(y : ℝ) / 2 ≤ Real.log (jitterWidth y) := by
  have h₁ : 0 < Real.sqrt ((y : ℝ) + 1) := by positivity
  have h₂ : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ) := by positivity
  have hbound : 1 / Real.sqrt ((y : ℝ) + 1) ≤ jitterWidth y := by
    rw [jitterWidth_eq_sqrtCountWidth, sqrtCountWidth_eq_div, div_le_div_iff₀ h₁ h₂]
    have hle : Real.sqrt (y : ℝ) ≤ Real.sqrt ((y : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_div one_ne_zero h₁.ne', Real.log_one, zero_sub, Real.log_sqrt (by positivity)] at hlog
  have h := Real.log_le_sub_one_of_pos (show 0 < (y : ℝ) + 1 by positivity)
  linarith

private lemma log_jitterWidth_weighted_lower {x : ℝ} (hx : 0 ≤ x) :
    -x / 2 ≤ ∑' y : ℕ, poissonTrans 0 x y * Real.log (jitterWidth y) := by
  have hl : HasSum (fun y : ℕ ↦ poissonTrans 0 x y * (-(y : ℝ) / 2)) (-x / 2) := by
    convert (poisson_hasSum_mean hx).mul_right (-1 / 2) using 1
    · ext y
      ring
    · ring
  rw [← hl.tsum_eq]
  exact hl.summable.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (log_jitterWidth_lower y)
    (poisson_nonneg hx y)) (poisson_log_jitterWidth_summable hx)

lemma poisson_jitter_entropy_lower {x : ℝ} (hx : 0 ≤ x) :
    -x / 2 ≤ poissonJitterEntropy x := by
  unfold poissonJitterEntropy
  have hH : 0 ≤ Real.log 2 * (∑' y : ℕ, negPLogP (poissonTrans 0 x y)) := by
    apply mul_nonneg (Real.log_nonneg (by norm_num))
    apply tsum_nonneg
    intro y
    have hp : 0 ≤ poissonTrans 0 x y := poisson_nonneg hx y
    have hsum := poisson_hasSum_one hx
    have hle : poissonTrans 0 x y ≤ 1 := hsum.tsum_eq ▸ hsum.summable.le_tsum y (fun n _ ↦ poisson_nonneg hx n)
    by_cases h : poissonTrans 0 x y ≤ 0
    · simp [negPLogP, h]
    · simp only [negPLogP, ite_eq_right h, log2, neg_mul]
      have hlog : Real.log (poissonTrans 0 x y) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp hle) (Real.log_nonneg (by norm_num))
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp hlog)
  linarith [log_jitterWidth_weighted_lower hx]

lemma poisson_entropy_nats_hasSum_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun y : ℕ ↦ -poissonTrans 0 x y * Real.log (poissonTrans 0 x y))
      (Real.log 2 * (∑' y : ℕ, negPLogP (poissonTrans 0 x y))) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have hzero (y : ℕ) : -poissonTrans 0 0 y * Real.log (poissonTrans 0 0 y) = 0 := by
      cases y <;> simp [poisson_formula]
    have hzero' (y : ℕ) : negPLogP (poissonTrans 0 0 y) = 0 := by
      cases y <;> simp [poisson_formula, negPLogP, log2]
    simpa only [hzero, hzero', tsum_zero, mul_zero] using (hasSum_zero (α := ℝ) (β := ℕ))
  · simpa only [mul_neg, neg_mul] using poisson_entropy_nats_hasSum hpos

/-- The prepared expression is the differential entropy of the jittered Poisson law. -/
lemma poisson_jitterDensity_entropy {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t ↦ -jitterDensity (poissonTrans 0 x) t *
      Real.log (jitterDensity (poissonTrans 0 x) t)) ∧
    (∫ t, -jitterDensity (poissonTrans 0 x) t *
      Real.log (jitterDensity (poissonTrans 0 x) t)) = poissonJitterEntropy x := by
  have h := poisson_entropy_nats_hasSum_of_nonneg hx
  simpa only [poissonJitterEntropy, h.tsum_eq] using
    jitterDensity_entropy h.summable (poisson_log_jitterWidth_summable hx)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
