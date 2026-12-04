import OMAStatements.S_mo_432995

namespace OMA.P_mo_432995

open OMA.S_mo_432995

theorem solution :
    (∀ x y : ℤ, (2:ℤ) ∣ x+y → (x ≠ 0 ∨ y ≠ 0) → 2 ≤ |x|+|y|) ∧
    (|(1:ℤ)|+|1|=2 ∧ |(1:ℤ)|+|-1|=2 ∧ |(1:ℤ)*(-1)-1*1|=2) := by
  refine ⟨?_, by norm_num⟩
  rintro x y ⟨k, hk⟩ hne
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; omega
  · rw [abs_of_nonneg hx, abs_of_neg hy]; omega
  · rw [abs_of_neg hx, abs_of_nonneg hy]; omega
  · rw [abs_of_neg hx, abs_of_neg hy]; omega

end OMA.P_mo_432995

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := OMA.P_mo_432995.solution
