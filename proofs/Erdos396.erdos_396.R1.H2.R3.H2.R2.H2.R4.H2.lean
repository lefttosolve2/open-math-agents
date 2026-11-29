import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4
-- Credit: @al3j4ndr079
-- H2 := ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → L ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card
--
-- Proof: for 1 ≤ j ≤ L, p ^ j divides n + 1, so n % p ^ j = p ^ j - 1 and 2 * (n % p ^ j) ≥ p ^ j.
-- Since p ^ L ≤ n + 1 we have L ≤ n, so every j in Icc 1 L lies in the filtered set.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4.H2 := by
  intro p n L hp hn hd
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
  have hL : L < n + 1 :=
    lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.le_of_dvd (by omega) hd)
  calc L = (Finset.Icc 1 L).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hj.1, by omega⟩,
        key (p ^ j) (Nat.one_lt_pow (by omega) hp.one_lt) ((pow_dvd_pow p hj.2).trans hd)⟩
