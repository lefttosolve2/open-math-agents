import OMAStatements.S_mo_433664
import Mathlib

/-!
# Proof for mo-433664: Endpoint divergence of the arcsine density

On `(0, 1)`, `t * (1 - t)` is strictly positive and tends to `0` as `t → 0⁺`,
so `Real.pi * Real.sqrt (t * (1 - t)) → 0` within `(0, ∞)`, whence its
reciprocal diverges to `+∞`.
-/

open Filter
open scoped Topology

/-- Proof of `OMA.S_mo_433664.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have h1 : Tendsto (fun t : ℝ => t * (1 - t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1mt : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ht
    simpa using ht.mul h1mt
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t * (1 - t) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsqrt : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t)))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ => Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      simpa using tendsto_const_nhds.mul h0
    · filter_upwards [hpos] with t ht
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr ht)
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsqrt
