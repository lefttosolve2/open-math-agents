import OMAStatements.S_mo_426463
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨fun R _ h => ?_, fun R _ h => ?_⟩
  · have key : ∀ x y z : R, x * y * z + x * y * z = 0 := by
      intro x y z
      have e : x * y * z = -(x * y * z) := by
        calc x * y * z = x * (y * z) := mul_assoc _ _ _
          _ = -((y * z) * x) := h x (y * z)
          _ = -(y * (z * x)) := by rw [mul_assoc]
          _ = -(y * (-(x * z))) := by rw [h z x]
          _ = y * (x * z) := by rw [mul_neg, neg_neg]
          _ = (y * x) * z := (mul_assoc _ _ _).symm
          _ = (-(x * y)) * z := by rw [h y x]
          _ = -(x * y * z) := neg_mul _ _
      have e2 : x * y * z + x * y * z = x * y * z + -(x * y * z) := congrArg (x * y * z + ·) e
      rw [e2, add_neg_cancel]
    refine ⟨key, fun h2 x y z l => ?_⟩
    have hz : x * y * z = 0 := h2 _ (key x y z)
    rw [hz]
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.foldl_cons, zero_mul, ih]
  · have h1 := h 1 1
    rw [mul_one] at h1
    have h2 : (2:R) = 0 := by
      calc (2:R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by rw [← h1]
        _ = 0 := add_neg_cancel 1
    refine ⟨h2, fun x y => ?_⟩
    rw [h x y]
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul, h2, zero_mul]
