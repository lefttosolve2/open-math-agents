import OMAStatements.S_mse_4305223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4305223.main := by
  intro a h0 h
  have hb : ∀ n, 1 ≤ a n ∧ a n < 2 := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [h k]
      have hp : 0 < a k + 3 := by linarith
      constructor
      · rw [le_div_iff₀ hp]; linarith
      · rw [div_lt_iff₀ hp]; linarith
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨h1, h2⟩ := hb n
  rw [h n, le_div_iff₀ (by linarith)]
  nlinarith
