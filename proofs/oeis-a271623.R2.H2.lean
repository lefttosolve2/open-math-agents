import OMAReductions.R_oeis_a271623_R2

/-!
# A lower bound from the odd steps in any window of A271623

Source: https://oeis.org/A271623
Credit: @tyagishubham177
-/

open OMA.S_oeis_a271623 OMA.R_oeis_a271623_R2

lemma orbit_positive (t : ℕ) : 1 ≤ term t := by
  induction t with
  | zero => norm_num [term]
  | succ t ih =>
    rw [advance]
    split <;> omega

theorem OMA.solution : OMA.R_oeis_a271623_R2.H2 := by
  intro t n
  induction n with
  | zero => simpa using orbit_positive t
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_succ t n, advance (t + n), pow_succ (2 : ℕ) n]
    by_cases h : term (t + n) % 2 = 1
    · rw [if_pos h, if_pos h, pow_succ (14 : ℕ)]
      calc
        _ ≤ 2 ^ n * term (t + n) * 14 := Nat.mul_le_mul_right _ ih
        _ = 2 ^ n * 2 * (7 * term (t + n)) := by ring
        _ ≤ 2 ^ n * 2 * (7 * term (t + n) + 1) := Nat.mul_le_mul_left _ (by omega)
    · have heven : 2 * (term (t + n) / 2) = term (t + n) := by omega
      rw [if_neg h, if_neg h, Nat.add_zero, Nat.mul_assoc (2 ^ n) 2, heven]
      exact ih
