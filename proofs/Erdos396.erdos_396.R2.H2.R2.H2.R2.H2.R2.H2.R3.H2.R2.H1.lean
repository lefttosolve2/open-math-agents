import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R3.H2.R2
-- Credit: @josusanmartin
-- Writing n mod p ^ (j + 1) as n mod p plus p times (n / p) mod p ^ j lifts the second alternative; the first is the case j = 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R2.H1 := by
  intro p n hp h
  rcases h with h | ⟨j, hj, h⟩
  · exact ⟨1, le_refl 1, by rw [pow_one]; exact h⟩
  · refine ⟨j + 1, by omega, ?_⟩
    have e : n % p ^ (j + 1) = n % p + p * (n / p % p ^ j) := by
      rw [pow_succ', Nat.mod_mul]
    rw [e, pow_succ']
    have h2 : p * p ^ j ≤ p * (2 * (n / p % p ^ j)) := Nat.mul_le_mul_left p h
    have h3 : p * (2 * (n / p % p ^ j)) = 2 * (p * (n / p % p ^ j)) := by ring
    omega
