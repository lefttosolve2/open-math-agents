import OMAStatements.S_mo_279890

private theorem iterate_pred_eq_sub (k n : ℕ) : (Nat.pred^[k]) n = n - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pred_eq_sub_one]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_279890.main := by
  refine ⟨?_, ?_, Nat.card_Iic⟩
  · intro k n
    rw [iterate_pred_eq_sub]
    omega
  · intro k x n hx
    rw [iterate_pred_eq_sub]
    omega
