import OMAStatements.S_mse_2336627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2336627.main := by
  rintro n ⟨h1, h2⟩
  rcases Nat.lt_or_ge n 3333333334 with h | h
  · have hle : n ≤ 3333333333 := by omega
    have := Nat.pow_le_pow_left hle 2
    norm_num at this h1
    omega
  · have := Nat.pow_le_pow_left h 2
    norm_num at this h2
    omega
