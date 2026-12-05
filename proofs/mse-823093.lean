import OMAStatements.S_mse_823093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_823093.main := by
  intro a h1 hrec
  have key : ∀ n, 1 ≤ n → 0 < a n ∧ a n < a (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hrec 1 le_rfl, h1]
      norm_num
    | succ k hk ih =>
      have hx := ih.1
      have hp : 0 < a (k + 1) := by linarith [ih.2]
      refine ⟨hp, ?_⟩
      have hy := hrec k hk
      rw [hrec (k + 1) (by omega)]
      have h1x : 0 < 1 + a k := by linarith
      have h1y : 0 < 1 + a (k + 1) := by linarith
      have e : a (k + 1) - 1 = a k / (1 + a k) := by
        rw [hy]
        ring
      have h3 : a k / (1 + a k) < a (k + 1) / (1 + a (k + 1)) := by
        rw [div_lt_div_iff₀ h1x h1y]
        nlinarith [ih.2]
      linarith
  intro n hn
  exact (key n hn).2
