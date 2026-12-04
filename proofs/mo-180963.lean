import OMAStatements.S_mo_180963
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have hn : n = n % 4 + 4 * (n / 4) := by omega
  constructor
  · intro h
    rw [hn]
    have hcases : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases hcases with h0 | h2
    · simp [h0, Nat.add_mod, Nat.mul_mod]
      grind
    · simp [h2, Nat.add_mod, Nat.mul_mod]
      grind
  · intro h
    rw [hn]
    have hcases : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · simp [h1, Nat.add_mod, Nat.mul_mod]
      grind
    · simp [h3, Nat.add_mod, Nat.mul_mod]
      grind
