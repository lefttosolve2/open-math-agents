import OMAStatements.S_mo_64159

namespace OMA.P_mo_64159

open OMA.S_mo_64159

theorem solution : ∀ x y : ℂ, x^2+y^2-1=0 → x-1=0 →
    x=1 ∧ y=0 ∧ (2*x)*0-(2*y)*1=0 := by
  intro x y h1 h2
  have hx : x = 1 := sub_eq_zero.mp h2
  subst hx
  have hy2 : y ^ 2 = 0 := by linear_combination h1
  have hy : y = 0 := eq_zero_of_pow_eq_zero hy2
  subst hy
  exact ⟨rfl, rfl, by ring⟩

end OMA.P_mo_64159

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := OMA.P_mo_64159.solution
