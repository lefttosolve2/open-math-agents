import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R1.H1.R2
-- Credit: @LK46DPA
-- H1 := ∀ p m j : ℕ, p ^ j ≤ 2 * (m % p ^ j) → ∃ r : ℕ, p ≤ 2 * (m / p ^ r % p)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2.H1 := by
  intro p m j h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases j with _ | j
    · simp [Nat.mod_one] at h
    · exact ⟨0, by simp⟩
  · by_contra! hlt
    have hbound : ∀ k : ℕ, 2 * (m % p ^ k) < p ^ k := by
      intro k
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        have hpk : 0 < p ^ k := pow_pos hp k
        have hdiv : m % p ^ (k + 1) = (m / p ^ k % p) * p ^ k + m % p ^ k := by
          have h1 : m = p ^ (k + 1) * (m / p ^ k / p) + ((m / p ^ k % p) * p ^ k + m % p ^ k) := by
            have hd1 := Nat.div_add_mod m (p ^ k)
            have hd2 := Nat.div_add_mod (m / p ^ k) p
            calc m = p ^ k * (m / p ^ k) + m % p ^ k := hd1.symm
              _ = p ^ k * (p * (m / p ^ k / p) + m / p ^ k % p) + m % p ^ k := by nth_rw 1 [← hd2]
              _ = p ^ (k + 1) * (m / p ^ k / p) + ((m / p ^ k % p) * p ^ k + m % p ^ k) := by
                rw [pow_succ]; ring
          have hlt_pow : (m / p ^ k % p) * p ^ k + m % p ^ k < p ^ (k + 1) := by
            have hq : m / p ^ k % p + 1 ≤ p := Nat.mod_lt _ hp
            have hr : m % p ^ k < p ^ k := Nat.mod_lt _ hpk
            calc (m / p ^ k % p) * p ^ k + m % p ^ k
                < (m / p ^ k % p) * p ^ k + p ^ k := Nat.add_lt_add_left hr _
              _ = (m / p ^ k % p + 1) * p ^ k := by ring
              _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hq
              _ = p ^ (k + 1) := by rw [pow_succ, mul_comm]
          conv_lhs => rw [h1]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_pow]
        have hk := hlt k
        have h1 : 2 * (m / p ^ k % p) + 1 ≤ p := hk
        calc 2 * (m % p ^ (k + 1))
            = 2 * (m / p ^ k % p) * p ^ k + 2 * (m % p ^ k) := by rw [hdiv]; ring
          _ < 2 * (m / p ^ k % p) * p ^ k + p ^ k := Nat.add_lt_add_left ih _
          _ = (2 * (m / p ^ k % p) + 1) * p ^ k := by ring
          _ ≤ p * p ^ k := Nat.mul_le_mul_right _ h1
          _ = p ^ (k + 1) := by rw [pow_succ, mul_comm]
    exact absurd h (not_le_of_gt (hbound j))

