import OMAStatements.S_mo_228147

namespace OMA.P_mo_228147
open OMA.S_mo_228147

theorem solution : ∀ (K : Type) [Field K] (r b c x y : K), r ≠ 0 →
    ((r ^ 3 * y) ^ 2 = (r ^ 2 * x) ^ 3 + (r ^ 2) ^ 2 * b * (r ^ 2 * x) + (r ^ 2) ^ 3 * c ↔
      y ^ 2 = x ^ 3 + b * x + c) := by
  intro K _ r b c x y hr
  have hr6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr
  constructor
  · intro h
    apply mul_left_cancel₀ hr6
    linear_combination h
  · intro h
    linear_combination r ^ 6 * h

end OMA.P_mo_228147

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := OMA.P_mo_228147.solution
