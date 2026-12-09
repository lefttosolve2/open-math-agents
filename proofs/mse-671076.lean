import OMAStatements.S_mse_671076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_671076.main := by
  intro p n hp h
  rcases n with _ | m
  · simp at h
  · have hp' : p = m * (m ^ 2 + 3 * m + 3) := by
      have h' : p + 1 = m * (m ^ 2 + 3 * m + 3) + 1 := by rw [h]; ring
      exact Nat.add_right_cancel h'
    rw [hp'] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨_, h2⟩ | ⟨_, h2⟩
    · nlinarith
    · rw [hp', h2]
      norm_num
