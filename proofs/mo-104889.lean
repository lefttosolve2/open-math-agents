import OMAStatements.S_mo_104889

-- Adapted from the Apache-2.0 open batch PR #187411 by xor2k.

open OMA.S_mo_104889

theorem OMA.solution : type_of% @OMA.S_mo_104889.main := by
  intro n
  constructor <;> unfold Q <;> ring
