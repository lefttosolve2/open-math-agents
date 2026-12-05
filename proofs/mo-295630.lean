import OMAStatements.S_mo_295630
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨fun z => rfl, ?_, ?_⟩
  · intro hF
    have hr : IsRegular (2 : ℤ) := isRegular_of_ne_zero (by norm_num)
    have h := Module.Flat.isSMulRegular_of_isRegular (M := ℤ × ZMod 2) hr
    have h1 : (2 : ℤ) • ((0 : ℤ), (1 : ZMod 2)) = (2 : ℤ) • (0 : ℤ × ZMod 2) := by
      ext <;> simp <;> decide
    have := h h1
    simp [Prod.ext_iff] at this
  · intro R _ x y hx hx2 hy hy2
    refine ⟨by rw [mul_add, hx, hy, add_zero], ?_, by rw [mul_neg, hx, neg_zero], ?_⟩
    · have hxy : 2 * (x * y) = 0 := by rw [← mul_assoc, hx, zero_mul]
      have : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
      rw [this, hxy, hx2, hy2, add_zero]
    · have : -x = x := by
        have : x + x = 0 := by rw [← two_mul, hx]
        exact neg_eq_of_add_eq_zero_right this
      rw [this, hx2]
