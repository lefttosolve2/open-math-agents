import OMAStatements.S_oeis_a224217
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have hb : b % 6 = 0 ∨ b % 6 = 1 ∨ b % 6 = 2 ∨ b % 6 = 3 ∨ b % 6 = 4 ∨ b % 6 = 5 := by omega
  have e : b ^ 2 + 4 * b + 9 = b * b + 4 * b + 9 := by ring
  rcases hb with h|h|h|h|h|h <;> first | exact h | exfalso
  all_goals
    first
    | (have : 2 ∣ b ^ 2 + 4 * b + 9 := by rw [e, Nat.dvd_iff_mod_eq_zero]; simp [Nat.add_mod, Nat.mul_mod, show b % 2 = 1 by omega]
       rcases h2 this with h|h <;> nlinarith [Nat.zero_le b])
    | (have : 3 ∣ b ^ 2 + 4 * b + 9 := by rw [e, Nat.dvd_iff_mod_eq_zero]; simp [Nat.add_mod, Nat.mul_mod, show b % 3 = b % 6 % 3 by omega, h]
       rcases h3 this with h|h <;> nlinarith [Nat.zero_le b])
