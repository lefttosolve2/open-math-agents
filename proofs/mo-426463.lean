import OMAStatements.S_mo_426463

open OMA.S_mo_426463

namespace OMA.P_mo_426463

theorem foldl_zero {R : Type} [NonUnitalRing R] (l : List R) :
    l.foldl (· * ·) (0 : R) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.foldl, ih]

theorem two_kill {R : Type} [NonUnitalRing R] (h : ∀ x y : R, x * y = -(y * x))
    (x y z : R) : (x * y * z) + (x * y * z) = 0 := by
  have h1 : x * y * z = -(x * y * z) := by
    calc x * y * z = -(z * (x * y)) := h _ _
      _ = -((z * x) * y) := by rw [mul_assoc]
      _ = -((-(x * z)) * y) := by rw [h z x]
      _ = x * (z * y) := by rw [neg_mul, neg_neg, mul_assoc]
      _ = x * (-(y * z)) := by rw [h z y]
      _ = -(x * y * z) := by rw [mul_neg, mul_assoc]
  have h2 : (x * y * z) + (x * y * z) = (x * y * z) + -(x * y * z) := by
    rw [← h1]
  rw [h2, add_neg_cancel]

end OMA.P_mo_426463

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨fun R _ h => ⟨OMA.P_mo_426463.two_kill h, ?_⟩, fun R _ h => ?_⟩
  · intro htor x y z l
    have h0 : x * y * z = 0 := htor _ (OMA.P_mo_426463.two_kill h x y z)
    rw [h0]
    exact OMA.P_mo_426463.foldl_zero l
  · have h11 : (1 : R) * 1 = -((1 : R) * 1) := h 1 1
    rw [one_mul] at h11
    have h2 : (2 : R) = 0 := by
      rw [← one_add_one_eq_two]
      calc (1 : R) + 1 = 1 + -1 := by rw [← h11]
        _ = 0 := add_neg_cancel 1
    refine ⟨h2, fun x y => ?_⟩
    have h3 : y * x + y * x = 0 := by
      rw [← two_mul, h2, zero_mul]
    have h4 : y * x = -(y * x) := eq_neg_of_add_eq_zero_left h3
    rw [h x y, ← h4]
