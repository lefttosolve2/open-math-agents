import OMAStatements.S_mo_364081

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def chooseFast (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseFast n k * (n - k) / (k + 1)

private lemma chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  induction k with
  | zero => simp [chooseFast]
  | succ k ih =>
    simp only [chooseFast, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos k)

theorem OMA.solution : type_of% @OMA.S_mo_364081.main := by
  intro h hh
  rw [← chooseFast_eq, Nat.odd_iff]
  revert h hh
  decide +kernel
