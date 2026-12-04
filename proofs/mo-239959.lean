import OMAStatements.S_mo_239959

namespace OMA.P_mo_239959
open OMA.S_mo_239959

theorem solution :
    (units.product units).card = 4 ∧
    (∑ p ∈ units.product units, ((imageCube p.1) ∩ (imageCube p.2)).card) = 6 ∧
    (6 : ℚ) / 4 = 3 / 2 := by
  refine ⟨by decide, by decide, by norm_num⟩

end OMA.P_mo_239959

theorem OMA.solution : type_of% @OMA.S_mo_239959.main := OMA.P_mo_239959.solution
