import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2

/-! Proof of Erdos396.erdos_396.R10.H2.R2.H2 (Kummer's carry theorem for central binomials). -/

namespace OMA.P_Erdos396_erdos_396_R10_H2_R2_H2

private lemma central_carries_eq (n p b : ℕ) (hp : p.Prime) (hb : 2 * n < p ^ b) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 b).filter (fun j => Odd ((2 * n) / p ^ j))).card := by
  by_cases hn : n = 0
  · subst hn; simp
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
  have hcb_ne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmul : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith [mul_assoc ((2 * n).choose n) n.factorial n.factorial]
  have hval : padicValNat p ((2 * n).choose n) + 2 * padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := congrArg (padicValNat p) hmul
    rw [padicValNat.mul hcb_ne (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)] at h1
    omega
  have hleg2n : padicValNat p (2 * n).factorial = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j :=
    padicValNat_factorial (Nat.log_lt_of_lt_pow (by omega) hb)
  have hlegn : padicValNat p n.factorial = ∑ j ∈ Finset.Ico 1 b, n / p ^ j :=
    padicValNat_factorial (Nat.log_lt_of_lt_pow hn (by omega))
  have hdiff : ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      padicValNat p ((2 * n).choose n) := by
    have hle : ∀ j ∈ Finset.Ico 1 b, 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
      intro j _
      have hpos : 0 < p ^ j := pow_pos hp.pos j
      rw [Nat.le_div_iff_mul_le hpos]
      have := Nat.div_mul_le_self n (p ^ j)
      linarith
    have hsub := Finset.sum_tsub_distrib (Finset.Ico 1 b) hle
    rw [← Finset.mul_sum, ← hleg2n, ← hlegn] at hsub
    omega
  rw [← hdiff]
  have hterm : ∀ j ∈ Finset.Ico 1 b,
      (2 * n) / p ^ j - 2 * (n / p ^ j) = if Odd ((2 * n) / p ^ j) then 1 else 0 := by
    intro j _
    set q := p ^ j
    have hq : 0 < q := pow_pos hp.pos j
    have h1 : 2 * (n / q) ≤ (2 * n) / q := by
      rw [Nat.le_div_iff_mul_le hq]; linarith [Nat.div_mul_le_self n q]
    have h2 : (2 * n) / q ≤ 2 * (n / q) + 1 := by
      have hn : n < (n / q + 1) * q := by
        have := Nat.div_add_mod n q
        have := Nat.mod_lt n hq
        nlinarith
      have h2n : 2 * n < (2 * (n / q) + 2) * q := by linarith
      have := (Nat.div_lt_iff_lt_mul hq).mpr h2n
      omega
    by_cases hodd : Odd ((2 * n) / q)
    · rw [if_pos hodd]
      rcases hodd with ⟨m, hm⟩
      omega
    · rw [if_neg hodd]
      rw [Nat.not_odd_iff_even] at hodd
      rcases hodd with ⟨m, hm⟩
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]

theorem h2_93766 :
    ∀ n p b : ℕ, p.Prime → 2 * n < p ^ b →
      n.centralBinom.factorization p ≤
        ((Finset.Ico 1 b).filter (fun j => Odd ((2 * n) / p ^ j))).card := by
  intro n p b hp hb
  exact (central_carries_eq n p b hp hb).le

theorem h2_93758 :
    ∀ n p : ℕ, p.Prime →
      ((Finset.Icc 1 (2 * n)).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
        (Nat.centralBinom n).factorization p := by
  intro n p hp
  have hb : 2 * n < p ^ (2 * n + 1) := by
    have h2 : 2 ^ (2 * n + 1) ≤ p ^ (2 * n + 1) := Nat.pow_le_pow_left hp.two_le _
    have hlt : 2 * n < 2 ^ (2 * n + 1) := lt_trans (Nat.lt_succ_self (2 * n)) (Nat.lt_two_pow_self)
    exact lt_of_lt_of_le hlt h2
  rw [central_carries_eq n p (2 * n + 1) hp hb]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hj, hcarry⟩
    refine ⟨hj, ?_⟩
    set q := p ^ j
    have hq : 0 < q := pow_pos hp.pos j
    have hdiv := Nat.div_add_mod n q
    have hmod := Nat.mod_lt n hq
    have h2n : 2 * n = q * (2 * (n / q) + 1) + (2 * (n % q) - q) := by
      have : q * (2 * (n / q) + 1) = 2 * (q * (n / q)) + q := by ring
      omega
    have hrem : 2 * (n % q) - q < q := by omega
    have hquot : (2 * n) / q = 2 * (n / q) + 1 := by
      rw [h2n, Nat.mul_add_div hq, Nat.div_eq_of_lt hrem, add_zero]
    rw [hquot]
    exact ⟨n / q, rfl⟩
  · rintro ⟨hj, hodd⟩
    refine ⟨hj, ?_⟩
    set q := p ^ j
    have hq : 0 < q := pow_pos hp.pos j
    have hdiv := Nat.div_add_mod n q
    have hmod := Nat.mod_lt n hq
    by_contra hlt
    push Not at hlt
    have h2n : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
      have : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
      omega
    have hquot : (2 * n) / q = 2 * (n / q) := by
      rw [h2n, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, add_zero]
    rw [hquot] at hodd
    rcases hodd with ⟨m, hm⟩
    omega

end OMA.P_Erdos396_erdos_396_R10_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2.H2 :=
  OMA.P_Erdos396_erdos_396_R10_H2_R2_H2.h2_93758
