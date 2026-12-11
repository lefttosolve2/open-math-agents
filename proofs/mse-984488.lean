import OMAStatements.S_mse_984488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_984488.main := by
  intro b
  constructor
  · intro h
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b <;> simp_all
    · exfalso
      have key : ∀ n : ℕ, 2 ≤ n → 2 ^ n + 1 < 3 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          rw [pow_succ, pow_succ]
          first | omega | linarith
      have := key b hb
      omega
  · intro h
    subst h
    norm_num
