import OMAStatements.S_mo_324387
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, ?_⟩
  show ((3*5^2+5 : OMA.S_mo_324387.F)/(2*2))^2 - 2*5 = 5
    ∧ ((3*5^2+5 : OMA.S_mo_324387.F)/(2*2))*(5-5)-2 = 5 ∧ (2:OMA.S_mo_324387.F)+5=0
  decide +kernel
