import OMAStatements.S_mo_240464

namespace OMA.P_mo_240464

theorem solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h had heh
  by_contra h0
  push_neg at h0
  rcases h0 with ⟨h1, h2⟩
  have ha0 : a * (e * h - f * g) = 0 := by linear_combination e * h2 - f * h1
  have hc0 : c * (e * h - f * g) = 0 := by linear_combination g * h2 - h * h1
  have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_right heh
  have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_right heh
  apply had
  rw [ha, hc]
  ring

end OMA.P_mo_240464

theorem OMA.solution : type_of% @OMA.S_mo_240464.main :=
  OMA.P_mo_240464.solution
