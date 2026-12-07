import OMAStatements.S_mse_123712
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_123712.main := by
  intro f hq hirr x hx hc
  have hnb1 : (nhdsWithin x {t : ℝ | Irrational t}).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [dense_irrational.closure_eq]; exact Set.mem_univ x)
  have hnb2 : (nhdsWithin x (Set.range ((↑) : ℚ → ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [Rat.denseRange_cast.closure_range]; exact Set.mem_univ x)
  have a1 : Filter.Tendsto f (nhdsWithin x {t : ℝ | Irrational t}) (nhds (f x)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have a2 : Filter.Tendsto f (nhdsWithin x {t : ℝ | Irrational t}) (nhds (-x)) := by
    have hn : Filter.Tendsto (fun t : ℝ => -t) (nhdsWithin x {t : ℝ | Irrational t}) (nhds (-x)) :=
      (continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds
    refine hn.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hirr t ht).symm
  have b1 : Filter.Tendsto f (nhdsWithin x (Set.range ((↑) : ℚ → ℝ))) (nhds (f x)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have b2 : Filter.Tendsto f (nhdsWithin x (Set.range ((↑) : ℚ → ℝ))) (nhds x) := by
    have hn : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin x (Set.range ((↑) : ℚ → ℝ))) (nhds x) :=
      (continuous_id.tendsto x).mono_left nhdsWithin_le_nhds
    refine hn.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨q, rfl⟩ := ht
    exact (hq q).symm
  have e1 : f x = -x := tendsto_nhds_unique a1 a2
  have e2 : f x = x := tendsto_nhds_unique b1 b2
  exact hx (by linarith)
