import OMAStatements.S_mse_1692527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1692527.main := by
  intro a h1 h2 hrec
  have key : ∀ n : ℕ, a (n + 1) = (n : ℝ) + 1 ∧ a (n + 2) = (n : ℝ) + 2 := by
    intro n
    induction n with
    | zero => exact ⟨by simp [h1], by simp [h2]⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · show a (k + 2) = ((k + 1 : ℕ) : ℝ) + 1
        rw [ih.2]
        push_cast
        ring
      · have hr := hrec (k + 2) (by omega)
        have e : k + 2 - 1 = k + 1 := by omega
        rw [e, ih.1, ih.2] at hr
        have hd : ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 := by ring
        rw [hd, div_one] at hr
        show a (k + 2 + 1) = ((k + 1 : ℕ) : ℝ) + 2
        push_cast at hr ⊢
        linarith
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  push_cast
  exact (key m).1
