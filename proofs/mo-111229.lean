import OMAStatements.S_mo_111229
import Mathlib

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_111229.main := by
  intro Ω _ μ f g hlim
  filter_upwards [hlim] with x hl
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hl)
  exact ⟨C, fun n => by simpa [Real.norm_eq_abs] using hC _ ⟨n, rfl⟩⟩
