import OMAStatements.S_mo_96334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96334.main := by
  change [OMA.S_mo_96334.egyptCount 1, OMA.S_mo_96334.egyptCount 2,
    OMA.S_mo_96334.egyptCount 3, OMA.S_mo_96334.egyptCount 4,
    OMA.S_mo_96334.egyptCount 5, OMA.S_mo_96334.egyptCount 6] = _
  decide +kernel
