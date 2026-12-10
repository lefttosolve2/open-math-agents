import OMAStatements.S_mo_426463

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  constructor
  · intro R _ hanti
    have htriple : ∀ x y z : R, (x * y * z) + (x * y * z) = 0 := by
      intro x y z
      have h1 : x * y * z = -(x * y * z) := by
        calc x * y * z = -(z * (x * y)) := hanti (x * y) z
          _ = -((z * x) * y) := by rw [mul_assoc]
          _ = -(-(y * (z * x))) := by rw [hanti (z * x) y]
          _ = y * (z * x) := neg_neg _
          _ = (y * z) * x := (mul_assoc y z x).symm
          _ = -(x * (y * z)) := hanti (y * z) x
          _ = -(x * y * z) := by rw [mul_assoc]
      calc (x * y * z) + (x * y * z) = -(x * y * z) + (x * y * z) := by conv_lhs => arg 1; rw [h1]
        _ = 0 := neg_add_cancel _
    refine ⟨htriple, ?_⟩
    intro hnotor x y z l
    have h0 : x * y * z = 0 := hnotor _ (htriple x y z)
    rw [h0]
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldl_cons, zero_mul]
      exact ih
  · intro R _ hanti
    have h2 : (2 : R) = 0 := by
      have h1 : (1 : R) * 1 = -(1 * 1) := hanti 1 1
      simp only [mul_one] at h1
      calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := by conv_lhs => arg 1; rw [h1]
        _ = 0 := neg_add_cancel _
    refine ⟨h2, ?_⟩
    intro x y
    have hneg : ∀ a : R, -a = a := by
      intro a
      have ha : a + a = 0 := by
        calc a + a = (1 + 1) * a := by rw [add_mul, one_mul]
          _ = (2 : R) * a := by rw [one_add_one_eq_two]
          _ = 0 * a := by rw [h2]
          _ = 0 := zero_mul a
      exact neg_eq_iff_add_eq_zero.mpr ha
    rw [hanti x y, hneg]
