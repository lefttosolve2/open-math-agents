import OMAStatements.S_mse_3381956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3381956.main := by
  intro n
  have e : 3 ^ (3 * n) + 3 ^ (2 * n) + 3 ^ n + 1 = (3 ^ n + 1) * ((3 ^ n) ^ 2 + 1) := by ring
  have ho : Odd (3 ^ n : ℕ) := Odd.pow (by decide)
  obtain ⟨a, ha⟩ : Even (3 ^ n + 1 : ℕ) := ho.add_one
  obtain ⟨b, hb⟩ : Even ((3 ^ n) ^ 2 + 1 : ℕ) := (ho.pow (n := 2)).add_one
  rw [e, ha, hb]
  exact ⟨a * b, by ring⟩
