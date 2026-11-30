import OMAStatements.S_mo_155506
import Mathlib.Algebra.MonoidAlgebra.Basic

-- x₁x₂ - x₂x₁ = y₁s₁ - s₁y₁ (y₁ and y₂ commute), and y₁s₁ ≠ s₁y₁, y₁y₂, y₂y₁ (evaluate at 1:
-- 2, 0, 3, 3). So the coefficient of y₁s₁ is 1 in x₁x₂ and 0 in x₂x₁.

namespace OMA.P155506

open OMA.S_mo_155506

theorem v1 : (y₁ * s₁) 1 = 2 := by decide
theorem v2 : (s₁ * y₁) 1 = 0 := by decide
theorem v3 : (y₁ * y₂) 1 = 3 := by decide
theorem v4 : (y₂ * y₁) 1 = 3 := by decide

end OMA.P155506

open OMA.S_mo_155506 OMA.P155506 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  classical
  intro h
  have h' := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm ℤ) => f.coeff (y₁ * s₁)) h
  simp only [x₁, x₂, mul_add, add_mul, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
    one_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply] at h'
  have n1 : y₁ * y₂ ≠ y₁ * s₁ := fun e => by
    have := congrArg (fun g : Equiv.Perm ℤ => g 1) e
    simp only [v1, v3] at this
    norm_num at this
  have n2 : y₂ * y₁ ≠ y₁ * s₁ := fun e => by
    have := congrArg (fun g : Equiv.Perm ℤ => g 1) e
    simp only [v1, v4] at this
    norm_num at this
  have n3 : s₁ * y₁ ≠ y₁ * s₁ := fun e => by
    have := congrArg (fun g : Equiv.Perm ℤ => g 1) e
    simp only [v1, v2] at this
    norm_num at this
  rw [if_neg n2, if_neg n3] at h'
  split_ifs at h' <;> norm_num at h'
