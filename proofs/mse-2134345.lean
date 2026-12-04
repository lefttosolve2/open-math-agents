import OMAStatements.S_mse_2134345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2134345.main := by
  intro a h0 h1 hr
  have key : ∀ n : ℕ, a n = n * 3 ^ (n - 1) ∧ a (n + 1) = ((n : ℤ) + 1) * 3 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp [h0], by simp [h1]⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [ih.2, Nat.add_sub_cancel]
        push_cast
        ring
      · rw [show k + 1 + 1 = k + 2 by ring, hr k, ih.2, ih.1]
        rcases k with _ | j
        · norm_num
        · rw [Nat.add_sub_cancel]
          push_cast
          ring
  exact fun n => (key n).1
