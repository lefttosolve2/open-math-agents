import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R2
-- Credit: @al3j4ndr079
-- H3 := ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)
--
-- Proof: p ^ j divides p ^ L, hence n + 1, so n % p ^ j = p ^ j - 1; and 2 * (p ^ j - 1) ≥ p ^ j as p ^ j ≥ 2.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hd j hj
  rw [Finset.mem_Icc] at hj
  -- If P divides n + 1 and P ≥ 2, then n % P = P - 1, so 2 * (n % P) ≥ P.
  have key : ∀ P : ℕ, 2 ≤ P → P ∣ n + 1 → P ≤ 2 * (n % P) := by
    intro P hP hPd
    have hr : n % P < P := Nat.mod_lt _ (by omega)
    have h1 : (n % P + 1) % P = 0 := by
      rw [← Nat.mod_eq_zero_of_dvd hPd, Nat.add_mod n 1 P, Nat.mod_eq_of_lt (show 1 < P by omega)]
    have hge : P ≤ n % P + 1 := by
      by_contra h
      rw [Nat.mod_eq_of_lt (by omega : n % P + 1 < P)] at h1
      omega
    omega
  exact key (p ^ j) (Nat.one_lt_pow (by omega) hp.one_lt) ((pow_dvd_pow p hj.2).trans hd)
