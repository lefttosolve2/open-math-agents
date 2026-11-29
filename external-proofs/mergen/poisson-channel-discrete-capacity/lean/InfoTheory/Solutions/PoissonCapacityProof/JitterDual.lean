import InfoTheory.Solutions.PoissonCapacityProof.DualShape
import InfoTheory.Solutions.PoissonCapacityProof.JitterDensity

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

theorem jitterWidth_eq_dualCellWidth (y : ℕ) : jitterWidth y = dualCellWidth y := by
  simp only [jitterWidth, dualCellWidth, dualCellStart, Nat.cast_add, Nat.cast_one]

theorem dualFlatPmf_eq_uniformJitterMass (a : ℕ) : dualFlatPmf a = uniformJitterMass a := by
  ext y
  by_cases hy : y < a
  · simp [dualFlatPmf, dualPrefix, dualCellStart, uniformJitterMass, hy,
      jitterWidth_eq_dualCellWidth]
  · simp [dualFlatPmf, dualPrefix, uniformJitterMass, hy]

/-- The hard cutoff at (m^2) bin endpoints gives an exactly flat stabilized density. -/
theorem jitterDensity_dualFlatPmf (m : ℕ) :
    jitterDensity (dualFlatPmf (m ^ 2)) =
      (Ico 0 (2 * (m : ℝ))).indicator (fun _ => (2 * (m : ℝ))⁻¹) := by
  rw [dualFlatPmf_eq_uniformJitterMass, jitterDensity_uniformJitterMass]
  simp [Nat.cast_pow, Real.sqrt_sq, Nat.cast_nonneg]

/-- The exponentially extended dual reference has the same asymptotic jitter
as the flat cutoff reference in (L^1). -/
theorem tendsto_jitterDensity_dualPmf_l1 {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    Tendsto (fun m : ℕ =>
      ∫ t, |jitterDensity (dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B) t -
        (Ico 0 (2 * (m : ℝ))).indicator (fun _ => (2 * (m : ℝ))⁻¹) t|) atTop (𝓝 0) := by
  apply (tendsto_dualPmf_l1 hc B).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have ha : 0 < m ^ 2 := by positivity
  rw [← jitterDensity_dualFlatPmf,
    jitterDensity_integral_abs_sub (dualPmf_hasSum_one (m ^ 2) hb hc B).summable
      (dualFlatPmf_hasSum_one ha).summable]

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
