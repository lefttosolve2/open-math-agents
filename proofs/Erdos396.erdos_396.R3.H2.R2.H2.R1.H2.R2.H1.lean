import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p hp
  have : Fact p.Prime := ⟨hp⟩
  set b : ℕ := Nat.log p (2 * n) + 1
  have hIcc : Finset.Icc 1 (Nat.log p (2 * n)) = Finset.Ico 1 b := by
    ext r; simp [b]
  rw [hIcc]
  have hcb_mul : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← mul_assoc]
    simpa [Nat.two_mul] using Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hfac_eq : n.centralBinom.factorization p + 2 * n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
    have h := congrArg (fun x : ℕ => x.factorization p) hcb_mul
    rw [Nat.factorization_mul (Nat.centralBinom_ne_zero n)
      (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h
    simp only [Finsupp.coe_add, Pi.add_apply] at h
    omega
  have h2n_sum : (2 * n).factorial.factorization p =
      ∑ r ∈ Finset.Ico 1 b, (2 * n) / p ^ r := by
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial (Nat.lt_succ_self (Nat.log p (2 * n)))
  have hn_sum : n.factorial.factorization p =
      ∑ r ∈ Finset.Ico 1 b, n / p ^ r := by
    rw [Nat.factorization_def _ hp]
    have hlog : Nat.log p n < b := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    exact padicValNat_factorial hlog
  have hsplit : ∑ r ∈ Finset.Ico 1 b, (2 * n) / p ^ r =
      2 * (∑ r ∈ Finset.Ico 1 b, n / p ^ r) +
        ((Finset.Ico 1 b).filter (fun r => p ^ r ≤ 2 * (n % p ^ r))).card := by
    rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    have hmod : n % p ^ r < p ^ r := Nat.mod_lt n hpos
    have h2n : 2 * n = p ^ r * (2 * (n / p ^ r)) + 2 * (n % p ^ r) := by
      have hdm := Nat.div_add_mod n (p ^ r)
      linarith
    rw [h2n, Nat.mul_add_div hpos]
    congr 1
    split_ifs with h
    · have hlt : (2 * (n % p ^ r)) / p ^ r < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      have hge : 1 ≤ (2 * (n % p ^ r)) / p ^ r := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      omega
    · exact Nat.div_eq_of_lt (by omega)
  omega
