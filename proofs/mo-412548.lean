import OMAStatements.S_mo_412548
import Mathlib

/-! Heine-Borel: in the proper metric space `ℝ`, compact means closed and bounded. -/

theorem OMA.solution : type_of% @OMA.S_mo_412548.main := by
  intro s
  exact Metric.isCompact_iff_isClosed_bounded
