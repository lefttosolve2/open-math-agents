import OMAStatements.S_mse_73584
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_73584.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    push_cast
    rw [pow_succ]
    field_simp
    ring
