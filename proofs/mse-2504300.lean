import OMAStatements.S_mse_2504300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2504300.main := by
  intro a h1 h2 hrec n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
    · rw [h1]
      norm_num
    · rw [h2]
      norm_num
    · obtain ⟨p1, p2⟩ := ih (n - 1) (by omega) (by omega)
      obtain ⟨q1, q2⟩ := ih (n - 2) (by omega) (by omega)
      rw [hrec n h3]
      have hq : 0 < a (n - 2) := by linarith
      have r1 : 1 ≤ 2 / a (n - 2) := by
        rw [le_div_iff₀ hq]
        linarith
      have r2 : 2 / a (n - 2) ≤ 2 := by
        rw [div_le_iff₀ hq]
        linarith
      constructor <;> linarith
