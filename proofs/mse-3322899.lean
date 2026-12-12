import OMAStatements.S_mse_3322899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3322899.main := by
  intro N h1 hr
  have main : ∀ j n, N (j + 1) n = (n - 2).choose j := by
    intro j
    induction j with
    | zero => intro n; simp [h1]
    | succ j ih =>
      intro n
      rw [hr (j + 1) n (by omega)]
      simp only [ih]
      induction n with
      | zero => simp
      | succ n ihn =>
        rcases Nat.lt_or_ge n (j + 2) with h | h
        · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
        · rw [Finset.sum_Ico_succ_top (by omega), ihn]
          have e : n + 1 - 2 = (n - 2) + 1 := by omega
          rw [e, Nat.choose_succ_succ]
          first | omega | (simp only [Nat.succ_eq_add_one] at *; omega) | ac_rfl | (rw [Nat.add_comm]; rfl)
  intro k n hk _
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [main, Nat.add_sub_cancel]
