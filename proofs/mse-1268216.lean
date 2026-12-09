import OMAStatements.S_mse_1268216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1268216.main := by
  intro f hadd L hL
  have h2 : ∀ x, f (2 * x) = 2 * f x := fun x => by rw [two_mul x, hadd, two_mul (f x)]
  have hlim2 : Filter.Tendsto (fun x : ℝ => 2 * x) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h := (continuous_mul_left (2 : ℝ)).tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hA : Filter.Tendsto (fun x => f (2 * x)) (nhdsWithin 0 {0}ᶜ) (nhds L) := hL.comp hlim2
  have hB : Filter.Tendsto (fun x => f (2 * x)) (nhdsWithin 0 {0}ᶜ) (nhds (2 * L)) := by
    simp only [h2]
    exact hL.const_mul 2
  have := tendsto_nhds_unique hA hB
  linarith
