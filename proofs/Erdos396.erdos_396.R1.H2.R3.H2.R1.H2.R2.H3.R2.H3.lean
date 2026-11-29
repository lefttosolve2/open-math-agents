import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2
-- Credit: @tjbanks
-- H3 := ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

theorem oma_mod_top : ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j) := by
  intro n p L hp _ hL j hj
  rw [Finset.mem_Icc] at hj
  have hdvd : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hj.2) hL
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
  have hm : 0 < p ^ j := by omega
  have h1 := Nat.div_add_mod n (p ^ j)
  have h3 := Nat.mod_lt n hm
  obtain ⟨c, hc⟩ := hdvd
  have hr : n % p ^ j = p ^ j - 1 := by
    have : n = (p ^ j - 1) + p ^ j * (c - 1) := by
      rcases c with _ | c
      · omega
      · rw [Nat.add_sub_cancel]
        rw [Nat.mul_succ] at hc
        omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2.H3 :=
  oma_mod_top
