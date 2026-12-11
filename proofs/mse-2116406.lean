import OMAStatements.S_mse_2116406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2116406.main := by
  intro x h1 hs n hn
  have key : ∀ n, 1 ≤ n → 0 < x n ∧ 2 ≤ x n ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ n hn ih =>
      obtain ⟨hp, hq⟩ := ih
      have ht : 0 < 2 / x n := div_pos two_pos hp
      have hmul : x n * (2 / x n) = 2 := by
        first | exact mul_div_cancel₀ (2 : ℝ) hp.ne' | (field_simp [hp.ne']; ring) | field_simp [hp.ne']
      rw [hs n hn]
      constructor
      · linarith
      · nlinarith [sq_nonneg (x n - 2 / x n), hmul]
  exact (key n hn).2
