import OMAStatements.S_mo_382088

namespace OMA.P_mo_382088

open OMA.S_mo_382088

theorem solution : (69-48-1)*36 = 48*(48-32-1) ∧
    (2:ℤ)^2-(32-36)*2-(48-36)=0 ∧
    (-6:ℤ)^2-(32-36)*(-6)-(48-36)=0 ∧
    1+45+23=69 ∧ (48:ℤ)+45*2+23*(-6)=0 := by
  norm_num

end OMA.P_mo_382088

theorem OMA.solution : type_of% @OMA.S_mo_382088.main := OMA.P_mo_382088.solution
