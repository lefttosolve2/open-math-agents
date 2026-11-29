import OMAStatements.S_oeis_a027175
import Mathlib

open OMA.S_oeis_a027175 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027175.main := by
  have hc : ∀ j : ℕ, (Nat.centralBinom (j + 1) : ℚ) =
      2 * (2 * j + 1) / (j + 1) * Nat.centralBinom j := by
    intro j
    have h := Nat.succ_mul_centralBinom_succ j
    have h' : ((j : ℚ) + 1) * Nat.centralBinom (j + 1) = 2 * (2 * j + 1) * Nat.centralBinom j := by
      exact_mod_cast h
    field_simp
    linarith
  have hcen : ∀ j : ℕ, ((2 * j + 2).choose (j + 1) : ℚ) = Nat.centralBinom (j + 1) := by
    intro j
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = 2 * j + 2 by ring]
  have hodd : ∀ j : ℕ, ((2 * j + 1).choose j : ℚ) = Nat.centralBinom (j + 1) / 2 := by
    intro j
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = (2 * j + 1) + 1 by ring,
      Nat.choose_succ_succ, Nat.choose_symm_half]
    push_cast
    ring
  have hodd2 : ∀ j : ℕ, ((2 * j + 1).choose (j + 1) : ℚ) = Nat.centralBinom (j + 1) / 2 := by
    intro j
    rw [Nat.choose_symm_half, hodd]
  have hlow : ∀ j : ℕ, ((2 * j + 2).choose j : ℚ) = Nat.centralBinom (j + 1) * (j + 1) / (j + 2) := by
    intro j
    have h := Nat.choose_succ_right_eq (2 * j + 2) j
    rw [show 2 * j + 2 - j = j + 2 by omega] at h
    have h' : ((2 * j + 2).choose (j + 1) : ℚ) * (j + 1) = ((2 * j + 2).choose j : ℚ) * (j + 2) := by
      exact_mod_cast h
    rw [hcen] at h'
    field_simp
    linarith
  have ha : ∀ n : ℕ, (a n : ℚ) = Nat.centralBinom (n + 2) / 2 +
      Nat.centralBinom (n + 1) * (n + 1) / (n + 2) + Nat.centralBinom (n + 1) +
      Nat.centralBinom (n + 1) / 2 - 4 := by
    intro n
    simp only [a]
    push_cast
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, hodd (n + 1), hlow, hcen, hodd]
  intro n
  qify
  rw [ha, ha, ha, hc (n + 3), hc (n + 2), hc (n + 1)]
  push_cast
  field_simp
  ring
