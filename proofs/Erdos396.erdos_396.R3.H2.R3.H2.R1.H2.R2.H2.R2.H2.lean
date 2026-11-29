import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R2
-- Credit: @sn31122

private lemma two_mul_div_le (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd]
    have h := Nat.div_mul_le_self n d
    linarith

private lemma carry_of_dvd_succ {p j n : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hdvd : p ^ j ∣ n + 1) :
    1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
  obtain ⟨q, hq⟩ := hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : 2 ≤ p ^ j := by
    calc
      2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  have hqpos : 1 ≤ q := by
    rcases q with _ | q
    · simp at hq
    · omega
  have hpow_pos : 0 < p ^ j := by omega
  have hn_div : n / p ^ j = q - 1 := by
    have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel hqpos
    have h1 : (q - 1) * p ^ j ≤ n := by
      have : p ^ j * (q - 1) + p ^ j = n + 1 := by
        calc
          p ^ j * (q - 1) + p ^ j = p ^ j * ((q - 1) + 1) := by ring
          _ = p ^ j * q := by rw [hq1]
          _ = n + 1 := hq.symm
      nlinarith
    have h2 : n < q * p ^ j := by nlinarith
    have hlo : q - 1 ≤ n / p ^ j := (Nat.le_div_iff_mul_le hpow_pos).2 h1
    have hhi : n / p ^ j < q := (Nat.div_lt_iff_lt_mul hpow_pos).2 h2
    omega
  have h2n_div : 2 * q - 1 ≤ (2 * n) / p ^ j := by
    rw [Nat.le_div_iff_mul_le hpow_pos]
    have : (2 * q - 1) * p ^ j + p ^ j = 2 * (n + 1) := by
      have h2q : 1 ≤ 2 * q := by omega
      have hmul : (2 * q - 1 + 1) * p ^ j = 2 * (p ^ j * q) := by
        rw [Nat.sub_add_cancel h2q]
        ring
      rw [Nat.add_mul, one_mul] at hmul
      linarith
    omega
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro p a n hp hdvd
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  haveI : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := by
    rcases n with _ | n
    · have hle : p ^ a ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
      have h2 : 2 ≤ p ^ a := by
        calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
      omega
    · exact Nat.succ_pos n
  have hpow_le : p ^ a ≤ 2 * n := by
    have hle : p ^ a ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    omega
  set b := 2 * n + 1
  have hlt_2n : 2 * n < p ^ b := by
    calc
      2 * n < 2 ^ (2 * n) := Nat.lt_two_pow_self
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p ^ b := Nat.pow_le_pow_left hp.two_le b
  have hlt_n : n < p ^ b := lt_of_le_of_lt (by omega) hlt_2n
  have hab : a < b := by
    by_contra hba
    have hle : p ^ b ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hlog2n : Nat.log p (2 * n) < b :=
    Nat.log_lt_of_lt_pow (by omega) hlt_2n
  have hlogn : Nat.log p n < b :=
    Nat.log_lt_of_lt_pow (by omega) hlt_n
  have hfac2n : padicValNat p (2 * n).factorial = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j :=
    padicValNat_factorial hlog2n
  have hfacn : padicValNat p n.factorial = ∑ j ∈ Finset.Ico 1 b, n / p ^ j :=
    padicValNat_factorial hlogn
  have hcb_eq : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  have hpadic_cb : padicValNat p (Nat.centralBinom n) + 2 * padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := padicValNat.mul (p := p) (a := Nat.centralBinom n) (b := n.factorial * n.factorial)
      (Nat.centralBinom_pos n).ne' (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n))
    have h2 := padicValNat.mul (p := p) (a := n.factorial) (b := n.factorial)
      (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)
    rw [hcb_eq] at h1
    omega
  have hcb_sum : padicValNat p (Nat.centralBinom n) =
      ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    have hsum_add : ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) +
        2 * ∑ j ∈ Finset.Ico 1 b, n / p ^ j = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Nat.sub_add_cancel (two_mul_div_le n (p ^ j))
    omega
  rw [Nat.factorization_def _ hp, hcb_sum]
  have hsub_set : Finset.Icc 1 a ⊆ Finset.Ico 1 b := by
    intro j hj
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    omega
  calc
    a = (Finset.Icc 1 a).card := by simp
    _ = ∑ _j ∈ Finset.Icc 1 a, 1 := by simp
    _ ≤ ∑ j ∈ Finset.Icc 1 a, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      exact carry_of_dvd_succ hp hj.1 ((Nat.pow_dvd_pow p hj.2).trans hdvd)
    _ ≤ ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
      Finset.sum_le_sum_of_subset hsub_set
