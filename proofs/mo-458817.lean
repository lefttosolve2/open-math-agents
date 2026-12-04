import OMAStatements.S_mo_458817
import Mathlib

-- Problem: mo-458817, the integral over (0,1) of the indicator of t = 0 is discontinuous in t at 0
-- Upstream: formal-conjectures statements/mo-458817.lean:0 (declaration OMA.S_mo_458817.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF : ∀ t : ℝ, F t = if t = 0 then 1 else 0 := by
    intro t
    simp only [F]
    by_cases h : t = 0 <;> simp [h]
  refine ⟨by rw [hF]; simp, ?_⟩
  intro hc
  have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := hc.tendsto.comp hseq
  have h2 : (F ∘ fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) = fun _ => 0 := by
    funext n
    simp only [Function.comp]
    rw [hF, if_neg]
    positivity
  rw [h2, hF 0, if_pos rfl] at h1
  have h3 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at h3
