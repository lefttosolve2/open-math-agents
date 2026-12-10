import OMAStatements.S_mo_319968

open OMA.S_mo_319968

theorem OMA.solution : type_of% @OMA.S_mo_319968.main := by
  have h0 (n : ℕ) : A 0 n = n + 1 := rfl
  have h1 (m : ℕ) : A (m + 1) 0 = A m 1 := by
    simp [A, F]
  have h2 (m n : ℕ) : A (m + 1) (n + 1) = A m (A (m + 1) n) := by
    change (F m)^[n + 1 + 1] 1 = F m ((F m)^[n + 1] 1)
    exact Function.iterate_succ_apply' (F m) (n + 1) 1
  have he : A = ack := by
    funext m n
    induction m generalizing n with
    | zero => rw [h0, ack_zero]
    | succ m ih =>
      induction n with
      | zero => rw [h1, ack_succ_zero, ih]
      | succ n hn => rw [h2, ack_succ_succ, ih, hn]
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · rw [he]
    exact not_primrec₂_ack
  · rw [he]
    exact not_nat_primrec_ack_self
