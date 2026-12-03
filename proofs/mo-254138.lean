import OMAStatements.S_mo_254138

namespace OMA.P_mo_254138

theorem solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have hstep : 2 * max (x (k + 1) - x k) 0 = |x (k + 1) - x k| + (x (k + 1) - x k) := by
      rcases le_total (x (k + 1) - x k) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    linarith

end OMA.P_mo_254138

theorem OMA.solution : type_of% @OMA.S_mo_254138.main :=
  OMA.P_mo_254138.solution
