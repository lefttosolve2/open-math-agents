import OMAStatements.S_mse_4040997
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4040997.main := by
  intro a h1 h2 h3 hr n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | rfl | h4
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · rw [h3]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      rw [hr (k + 4) h4, show k + 4 - 3 = k + 1 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 1 = k + 3 by omega]
      have e1 := ih (k + 1) (by omega) (by omega)
      have e2 := ih (k + 2) (by omega) (by omega)
      have e3 := ih (k + 3) (by omega) (by omega)
      have p2 : (2 : ℕ) ^ (k + 2) = 2 ^ (k + 1) * 2 := by ring
      have p3 : (2 : ℕ) ^ (k + 3) = 2 ^ (k + 1) * 4 := by ring
      have p4 : (2 : ℕ) ^ (k + 4) = 2 ^ (k + 1) * 8 := by ring
      rw [p4]
      rw [p2] at e2
      rw [p3] at e3
      first | omega | linarith
