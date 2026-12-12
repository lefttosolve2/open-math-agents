import OMAStatements.S_mse_3101063
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3101063.main := by
  intro a h1 h2 hrec
  have h3 : a 3 = 5 / 2 := by
    have := hrec 1 le_rfl
    norm_num at this
    linarith
  have h4 : a 4 = 35 / 8 := by
    have := hrec 2 (by norm_num)
    norm_num at this
    linarith
  have h5 : a 5 = 63 / 8 := by
    have := hrec 3 (by norm_num)
    norm_num at this
    linarith
  have main : ∀ n : ℕ, 4 ≤ n → ((n : ℝ) + 1 / 3 < a n ∧ (n : ℝ) + 1 + 1 / 3 < a (n + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h4, show (4 : ℕ) + 1 = 5 from rfl, h5]
      norm_num
    | succ m hm ih =>
      obtain ⟨hA, hB⟩ := ih
      have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
      refine ⟨by push_cast; linarith, ?_⟩
      rw [show m + 1 + 1 = m + 2 from rfl, hrec m (by omega)]
      push_cast
      have key : 1 ≤ (2 * (m : ℝ) + 1) / ((m : ℝ) + 2) * a m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_lt_mul_of_pos_left hA (by positivity : (0 : ℝ) < 2 * m + 1)]
      linarith
  intro n hn
  exact (main n hn).1
