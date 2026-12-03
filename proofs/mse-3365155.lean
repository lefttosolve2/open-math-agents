import OMAStatements.S_mse_3365155
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3365155.main := by
  intro C h1 h n hn
  have key : ∀ x y : ℝ, 0 < x → x < y → x / (x + 1) < y / (y + 1) := by
    intro x y hx hxy
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have inv : ∀ n, 1 ≤ n → 3 / 2 ≤ C n ∧ C n < C (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h 1 le_rfl, h1]
      constructor <;> norm_num
    | succ n hn ih =>
      obtain ⟨ha, hb⟩ := ih
      have e := h n hn
      have k := key (C n) (C (n + 1)) (by linarith) hb
      have e2 := h (n + 1) (by omega)
      refine ⟨by linarith, ?_⟩
      linarith
  exact (inv n hn).2
