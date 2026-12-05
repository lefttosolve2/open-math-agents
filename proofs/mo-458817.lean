import OMAStatements.S_mo_458817
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  dsimp only
  have hF0 : (∫ _ in Set.Ioo (0 : ℝ) 1, if (0 : ℝ) = 0 then (1 : ℝ) else 0) = 1 := by simp
  refine ⟨hF0, ?_⟩
  intro hcont
  have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := hcont.tendsto.comp htend
  rw [hF0] at hlim
  have hzero : ((fun t : ℝ => ∫ _ in Set.Ioo (0 : ℝ) 1, if t = 0 then (1 : ℝ) else 0) ∘
      fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) = fun _ => 0 := by
    ext n
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [hne]
  rw [hzero] at hlim
  exact one_ne_zero (tendsto_const_nhds_iff.mp hlim).symm
