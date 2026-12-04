import OMAStatements.S_mse_2396104
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2396104.main := by
  intro m n hm hn h
  have h1 : (m + 1) * (n + 1) = 2017 := by
    have e : (m + 1) * (n + 1) = m + n + m * n + 1 := by ring
    omega
  have hp : Nat.Prime 2017 := by norm_num
  rcases hp.eq_one_or_self_of_dvd (m + 1) ⟨n + 1, h1.symm⟩ with h2 | h2
  · omega
  · rw [h2] at h1
    omega
