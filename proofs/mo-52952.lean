import OMAStatements.S_mo_52952
import Mathlib

open MeasureTheory Filter Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hb
  have hF : Bornology.IsBounded (frontier Ω) := hb.closure.subset frontier_subset_closure
  have hT : Tendsto (fun r => volume (thickening r (frontier Ω))) (nhdsWithin 0 (Ioi 0))
      (nhds (volume (frontier Ω))) := by
    refine tendsto_measure_thickening_of_isClosed ⟨1, one_pos, ?_⟩ isClosed_frontier
    exact (hF.thickening).measure_lt_top.ne
  constructor
  · intro h; rw [h] at hT; exact hT
  · intro h; exact tendsto_nhds_unique hT h
