import OMAStatements.S_mse_1027499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1027499.main := by
  have key : ∀ l : List ℕ, l.sum % 2 = (l.countP (fun d => d % 2 = 1)) % 2 := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.sum_cons, List.countP_cons]
      split <;> rename_i hx <;> simp at hx <;> omega
  intro n hn
  have h1 := Nat.modEq_digits_sum 2 3 (by norm_num) n
  have h2 := key (Nat.digits 3 n)
  rw [Nat.even_iff] at hn ⊢
  unfold Nat.ModEq at h1
  omega
