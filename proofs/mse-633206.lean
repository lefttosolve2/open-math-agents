import OMAStatements.S_mse_633206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_633206.main := by
  intro a r h n
  have ha : ∀ i : ℕ, a i = a 0 + i * r := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      have hk := h k
      push_cast
      linear_combination hk + ih
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, ha (m + 1), ha m, ha 1]
    push_cast
    ring
