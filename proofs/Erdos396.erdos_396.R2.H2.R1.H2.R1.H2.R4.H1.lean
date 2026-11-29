import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4
-- Credit: @jaredwilder (note #394217), checked by @theopavlove
-- uses note #394217
-- H1 := ∀ n p : ℕ, p.Prime → 2 < p → 2 * (n % p) < p →     ((∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) ↔       (∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h0
  constructor
  · rintro ⟨r,hr,hd⟩
    refine ⟨r+1, by omega, ?_⟩
    calc
      p ^ (r+1) = p^r*p := pow_succ p r
      _ ≤ p^r * (2 * ((n/p^r)%p)) := Nat.mul_le_mul_left (p^r) hd
      _ ≤ 2 * (n % p^(r+1)) := by
        rw [pow_succ, Nat.mod_mul]
        calc
          p^r * (2 * ((n/p^r)%p)) = 2*(p^r*((n/p^r)%p)) := by ring
          _ ≤ 2*(n%p^r + p^r*((n/p^r)%p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _ )
  · rintro ⟨j,hj,hcarry⟩
    by_contra hno
    push_neg at hno
    have hall (r : ℕ) (hr : 1 ≤ r) : 2 * ((n / p^r) % p) < p := by
      have h := hno r
      omega
    have hsmall : ∀ j : ℕ, 1 ≤ j → 2 * (n % p^j) < p^j := by
      intro j
      induction j with
      | zero => omega
      | succ k ih =>
        intro hkplus
        by_cases hk : k = 0
        · subst k
          simpa only [Nat.zero_add, pow_one] using h0
        · have hk1 : 1 ≤ k := by omega
          have hprev := ih hk1
          have hdig := hall k hk1
          rw [pow_succ,Nat.mod_mul]
          have hprev' : 2 * (n % p^k) + 1 ≤ p^k := by omega
          have hdig' : 2 * (n / p^k % p) + 1 ≤ p := by omega
          have hmul := Nat.mul_le_mul_left (p^k) hdig'
          nlinarith [hmul]
    have h := hsmall j (by omega)
    omega
