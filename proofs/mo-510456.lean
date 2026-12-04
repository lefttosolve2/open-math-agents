import OMAStatements.S_mo_510456
import Mathlib

-- The worked example a_{10,2} = 45 of the question: the eight listed first
-- appearances s_d and that every digit has appeared by k = 45. All the
-- quantifiers range over explicit finite intervals, so the kernel checks the
-- base-10 expansions directly; the recursion depth is raised because
-- deciding the later cases unfolds Nat.digits deeply.

set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_510456.main := by
  decide
