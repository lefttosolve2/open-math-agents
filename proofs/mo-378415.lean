import OMAStatements.S_mo_378415
import Mathlib

-- The sum of divisors of each n < 12 is below 28 n / 12, so 12 is superabundant. Case check.
-- Credit: @t1c1
-- Author: Thomas Ciszek

theorem OMA.solution : type_of% @OMA.S_mo_378415.main := by
  refine ⟨by norm_num, fun n h0 h12 => ?_⟩
  interval_cases n <;> decide
