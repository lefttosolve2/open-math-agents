import OMAStatements.S_mo_118386
import Mathlib

open OMA.S_mo_118386 in
-- The three sums are evaluated by kernel computation; primality by norm_num.
theorem OMA.solution : type_of% @OMA.S_mo_118386.main := by
  refine ⟨by decide +kernel, by norm_num, ⟨3738971, by norm_num, by decide +kernel⟩,
    ⟨2561821, by norm_num, by decide +kernel⟩⟩
