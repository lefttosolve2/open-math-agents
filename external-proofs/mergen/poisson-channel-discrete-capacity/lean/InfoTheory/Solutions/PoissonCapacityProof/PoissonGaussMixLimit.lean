import InfoTheory.Solutions.PoissonCapacityProof.JitterDual
import InfoTheory.Solutions.PoissonCapacityProof.JitterNormalLimit
import InfoTheory.Solutions.PoissonCapacityProof.PoissonEscape
import InfoTheory.Solutions.PoissonCapacityProof.WrapStability

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

/-- Jittering the flat count reference gives the uniform period density. -/
theorem jitterDensity_dualFlatPmf_ae_uniformPeriodDensity (m : ℕ) :
    jitterDensity (dualFlatPmf (m ^ 2)) =ᵐ[volume]
      uniformPeriodDensity (E := ℝ) (2 * (m : ℝ)) := by
  rw [jitterDensity_dualFlatPmf, uniformPeriodDensity]
  have hsets : Ico (0 : ℝ) (2 * (m : ℝ)) =ᵐ[volume] Ioc 0 (2 * (m : ℝ)) :=
    Ico_ae_eq_Ioc
  filter_upwards [hsets] with t ht
  simp [indicator_apply, ht, smul_eq_mul]

theorem tendsto_jitterDensity_l1_flat_of_output_flat
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) (p : ℕ → ℕ → ℝ)
    (hp : ∀ m, Summable (p m))
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ, |p m y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |jitterDensity (p m) t - uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ)) t|)
      atTop (𝓝 0) := by
  apply hclose.congr'
  filter_upwards [hM.eventually (eventually_gt_atTop (0 : ℕ))] with m hm
  have hu : Summable (dualFlatPmf (M m ^ 2)) :=
    (dualFlatPmf_hasSum_one (show 0 < M m ^ 2 by positivity)).summable
  rw [← jitterDensity_integral_abs_sub (hp m) hu]
  apply integral_congr_ae
  filter_upwards [jitterDensity_dualFlatPmf_ae_uniformPeriodDensity (M m)] with t ht
  rw [ht]

/-- Count stability transfers to physical Gaussian-mixture stability after
jittering and replacing each large-mean Poisson output by its Gaussian comparison. -/
theorem poissonGaussMix_close_to_uniform_of_output_flat_of_row_limit {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0))
    (hrow : Tendsto (fun x : ℝ => ∫ t, |jitterDensity (poissonTrans 0 x) t -
      ProbabilityTheory.gaussianPDFReal (2 * Real.sqrt x) 1 t|) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |gaussianMixtureDensity (fun i => 2 * Real.sqrt (pts m i)) (w m).pmf t -
        uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ)) t|) atTop (𝓝 0) := by
  let out (m : ℕ) := (mixLaw (w m) (poissonRows (pts m) (hx m))).pmf
  let g (m : ℕ) := gaussianMixtureDensity (fun i => 2 * Real.sqrt (pts m i)) (w m).pmf
  let u (m : ℕ) := uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ))
  have hout (m : ℕ) : Summable (out m) := (mixLaw (w m) (poissonRows (pts m) (hx m))).hasSum.summable
  have h0 : Tendsto (fun m : ℕ => ∫ t, |jitterDensity (out m) t - u m t|) atTop (𝓝 0) :=
    tendsto_jitterDensity_l1_flat_of_output_flat M hM out hout hclose
  have h1 : Tendsto (fun m : ℕ => ∫ t, |jitterDensity (out m) t - g m t|) atTop (𝓝 0) := by
    simpa only [out, g, mixLaw, poissonRows, poissonLaw, gaussianMixtureDensity] using
      tendsto_jitterDensity_gaussianMixture_l1 k w pts hx (poissonTrans 0)
        (fun _ h => poisson_hasSum_one h) (fun _ h => poisson_nonneg h)
        (fun x => 2 * Real.sqrt x) hrow (tendsto_poissonSmallInputMass_lt_zero_along M hM pts w hx hclose)
  have hbound : Tendsto (fun m : ℕ =>
      (∫ t, |jitterDensity (out m) t - g m t|) + (∫ t, |jitterDensity (out m) t - u m t|))
      atTop (𝓝 0) := by simpa only [add_zero] using h1.add h0
  change Tendsto (fun m : ℕ => ∫ t, |g m t - u m t|) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  apply Eventually.of_forall
  intro m
  have hg : Integrable (g m) := integrable_gaussianMixtureDensity _ _
  have hj : Integrable (jitterDensity (out m)) := (jitterDensity_integrable_integral (hout m)).1
  have hu : Integrable (u m) := integrable_uniformPeriodDensity _
  calc
    _ ≤ (∫ t, |g m t - jitterDensity (out m) t|) +
          (∫ t, |jitterDensity (out m) t - u m t|) := integral_abs_sub_triangle hg hj hu
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => abs_sub_comm _ _

theorem poissonGaussMix_close_to_uniform_of_output_flat {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |gaussianMixtureDensity (fun i => 2 * Real.sqrt (pts m i)) (w m).pmf t -
        uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ)) t|) atTop (𝓝 0) :=
  poissonGaussMix_close_to_uniform_of_output_flat_of_row_limit M hM pts w hx hclose
    (by simpa only [poissonJitterGaussian] using poisson_jitterDensity_gaussian_tendsto)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
