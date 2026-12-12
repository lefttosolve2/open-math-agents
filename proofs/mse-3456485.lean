import OMAStatements.S_mse_3456485
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3456485.main := by
  intro n hn
  clear hn
  have aux : ∀ m : ℕ, (3 : ℤ) ∣ 7 ^ m + 2 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨7 * c - 4, by linear_combination 7 * hc⟩
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := aux (k + 1)
    refine ⟨7 * c + d, ?_⟩
    push_cast
    linear_combination 7 * hc + 3 * hd
