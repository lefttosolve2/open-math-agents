import OMAStatements.S_mo_282904
import Mathlib

-- Problem mo-282904: another prime solution of a^3 + b^3 + c^3 = d^3 with a < b < c.
-- Upstream: statements/mo-282904.lean (declaration OMA.S_mo_282904.main)
--
-- Witness (OEIS A114923): 599^3 + 691^3 + 823^3 = 1033^3, and 599, 691, 823, 1033 are prime.

theorem OMA.solution : type_of% @OMA.S_mo_282904.main :=
  ⟨599, 691, 823, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by decide⟩
