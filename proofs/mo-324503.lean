import OMAStatements.S_mo_324503

-- Problem: MO 324503, SPP_n = TSPP_n * TSSCPP_{2n} for 1 ≤ n ≤ 6 (rational product identities).
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)
-- Each case is a finite rational computation.

open OMA.S_mo_324503

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_324503.main := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
