import OMAStatements.S_mo_52952

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  have hc : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ.closure.subset frontier_subset_closure)
  have hv : volume (thickening 1 (frontier Ω)) ≠ ∞ :=
    ((measure_mono (thickening_subset_cthickening 1 _)).trans_lt
      (hc.cthickening (r := 1)).measure_lt_top).ne
  have ht := tendsto_measure_thickening_of_isClosed ⟨1, zero_lt_one, hv⟩
    (isClosed_frontier (s := Ω))
  exact ⟨fun h => h ▸ ht, fun h => tendsto_nhds_unique ht h⟩
