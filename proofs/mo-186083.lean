import OMAStatements.S_mo_186083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ hnn hsupp hint
  exfalso
  -- The smoothness index is the top element, which means analytic, and an analytic
  -- function vanishing on an open set vanishes identically.
  have han : AnalyticOnNhd ℝ φ Set.univ := hφ.analyticOnNhd
  have hz : φ =ᶠ[nhds (2 : ℝ)] 0 := by
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with y hy
    exact hsupp y (fun h => absurd h.2 (not_le.mpr hy))
  have h0 : Set.EqOn φ 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _) hz
  have hφ0 : φ = 0 := funext fun y => h0 (Set.mem_univ y)
  rw [hφ0] at hint
  simp at hint
