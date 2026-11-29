import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2
-- Credit: @ultimatechris
-- H2 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n

namespace OMA.P_Erdos396_pow

-- If a prime power is at most twice a remainder, it is at most twice the dividend.
lemma pow_le_two_mul (n p j : ℕ) (_hp : p.Prime) (_hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ^ j ≤ 2 * n := by
  have h1 : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  omega

end OMA.P_Erdos396_pow

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H2 := by
  intro n p j hp hj h
  exact OMA.P_Erdos396_pow.pow_le_two_mul n p j hp hj h

