import OMAStatements.S_mo_412548
import Mathlib

/-!
Proof of mo-412548. The Heine–Borel theorem in ℝ: Metric.isCompact_iff_isClosed_bounded (ℝ is a proper space).
-/

open OMA.S_mo_412548

theorem OMA.solution : type_of% @OMA.S_mo_412548.main := by
  intro s
  exact Metric.isCompact_iff_isClosed_bounded
