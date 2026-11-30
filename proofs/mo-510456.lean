import OMAStatements.S_mo_510456
import Mathlib

/-! Finite check: the base-10 digits of `2k` for `k ≤ 45` are computed by the kernel. -/

theorem OMA.solution : type_of% @OMA.S_mo_510456.main := by
  decide +kernel
