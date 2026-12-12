import OMAStatements.S_mse_1773742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1773742.main := by
  intro n k
  have h1 : Nat.choose (n + 2) (k + 2) = Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 2) :=
    Nat.choose_succ_succ' (n + 1) (k + 1)
  have h2 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
    Nat.choose_succ_succ' n k
  have h3 : Nat.choose (n + 1) (k + 2) = Nat.choose n (k + 1) + Nat.choose n (k + 2) :=
    Nat.choose_succ_succ' n (k + 1)
  omega
