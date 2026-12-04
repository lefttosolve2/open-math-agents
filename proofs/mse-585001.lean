import OMAStatements.S_mse_585001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_585001.main := by
  intro n h2 h3
  have hr : n % 24 = 1 ∨ n % 24 = 5 ∨ n % 24 = 7 ∨ n % 24 = 11 ∨ n % 24 = 13 ∨ n % 24 = 17 ∨ n % 24 = 19 ∨ n % 24 = 23 := by omega
  have hm : n ≡ n % 24 [ZMOD 24] := (Int.mod_modEq n 24).symm
  have hsq : n ^ 2 ≡ 1 [ZMOD 24] := by
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr] at hm <;> exact (hm.pow 2).trans (by norm_num [Int.ModEq])
  exact hsq.symm.dvd
