import OMAStatements.S_mse_708373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_708373.main := by
  intro q
  refine ⟨fun n => (q : ℝ) + Real.sqrt 2 / ((n + 1 : ℕ) : ℝ), fun n => ?_, ?_⟩
  · first
    | exact (irrational_sqrt_two.div_natCast (by omega)).ratCast_add q
    | exact (irrational_sqrt_two.div_natCast (by omega)).ratCast_add
  · have h1 : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt 2 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    have h3 : Filter.Tendsto (fun n : ℕ => (q : ℝ) + Real.sqrt 2 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds ((q : ℝ) + 0)) :=
      tendsto_const_nhds.add h2
    rwa [add_zero] at h3
