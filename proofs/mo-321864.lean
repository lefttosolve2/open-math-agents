import OMAStatements.S_mo_321864

namespace OMA.P_mo_321864

open OMA.S_mo_321864

theorem solution : Function.Injective trans ∧
  (∀ x y : F, trans (2*x-y) = trans x * trans y * (trans x)⁻¹) ∧
  orderOf action = 3 := by
  refine ⟨by decide, by decide, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) (by decide)

end OMA.P_mo_321864

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := OMA.P_mo_321864.solution
