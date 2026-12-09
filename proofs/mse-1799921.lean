import OMAStatements.S_mse_1799921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1799921.main := by
  intro X _ f r hr hf
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε, hε, fun a ha => ?_⟩
  have h1 := hf a b
  have h2 := dist_nonneg (x := a) (y := b)
  nlinarith
