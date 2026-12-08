import OMAReductions.R_Erdos159_erdos_159_R4

-- Step Erdos159.erdos_159.R4.H2: hypothesis H2 of reduction Erdos159.erdos_159.R4
-- Credit: @nunukim
-- Only n = 1, 2, 3 occur, so the sum of the three values is a bound.

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4.H2 := by
  refine ⟨∑ m ∈ Finset.range 4, (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
    (SimpleGraph.completeGraph (Fin m)) : ℝ), Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _,
    fun n _ hn => ?_⟩
  exact Finset.single_le_sum (f := fun m => (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
    (SimpleGraph.completeGraph (Fin m)) : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 hn)
