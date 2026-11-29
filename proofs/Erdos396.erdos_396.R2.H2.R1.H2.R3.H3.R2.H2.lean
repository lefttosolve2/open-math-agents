import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2

/-! Base-p digit >= p/2 causes a carry at p^(r+1), so p | centralBinom n via Kummer/Legendre. -/

private lemma lt_two_pow (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private lemma dvd_centralBinom_of_carry {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hlt : 2 * (n / p ^ j) < (2 * n) / p ^ j) : p ∣ n.centralBinom := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hlt
  set b := max (j + 1) (2 * n + 1)
  have hb1 : 2 * n < p ^ b := by
    calc 2 * n < b := by omega
      _ < 2 ^ b := lt_two_pow b
      _ ≤ p ^ b := Nat.pow_le_pow_left hp.two_le b
  have hb2 : n < p ^ b := by omega
  have hcb : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at this
  have hcb_ne : n.centralBinom ≠ 0 := Nat.ne_of_gt (Nat.centralBinom_pos n)
  have hf_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hv : padicValNat p n.centralBinom + padicValNat p n.factorial + padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := congrArg (padicValNat p) hcb
    rw [padicValNat.mul (mul_ne_zero hcb_ne hf_ne) hf_ne,
      padicValNat.mul hcb_ne hf_ne] at h1
    exact h1
  have hL2 := padicValNat_factorial (p := p) (n := 2 * n) (b := b) (Nat.log_lt_of_lt_pow (by omega) hb1)
  have hL1 := padicValNat_factorial (p := p) (n := n) (b := b) (Nat.log_lt_of_lt_pow (by omega) hb2)
  have hle_all : ∀ i ∈ Finset.Ico 1 b, 2 * (n / p ^ i) ≤ (2 * n) / p ^ i := by
    intro i _
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    rw [Nat.le_div_iff_mul_le hpi]
    have hdm := Nat.div_mul_le_self n (p ^ i)
    calc 2 * (n / p ^ i) * p ^ i = 2 * (n / p ^ i * p ^ i) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hdm
  have hj_mem : j ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨hj, by omega⟩
  have hsum_lt : ∑ i ∈ Finset.Ico 1 b, 2 * (n / p ^ i) <
      ∑ i ∈ Finset.Ico 1 b, (2 * n) / p ^ i :=
    Finset.sum_lt_sum hle_all ⟨j, hj_mem, hlt⟩
  rw [← Finset.mul_sum] at hsum_lt
  rw [← hL1, ← hL2] at hsum_lt
  have hv_pos : 1 ≤ padicValNat p n.centralBinom := by omega
  have hd : p ^ 1 ∣ n.centralBinom := (pow_dvd_pow p hv_pos).trans pow_padicValNat_dvd
  simpa using hd

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2.H2 := by
  intro n p r hp hdig
  apply dvd_centralBinom_of_carry hp (j := r + 1) (by omega)
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hp1 : 0 < p ^ (r + 1) := pow_pos hp.pos (r + 1)
  have h1 : p ^ r * (n / p ^ r) + n % p ^ r = n := Nat.div_add_mod n (p ^ r)
  have h2 : p * ((n / p ^ r) / p) + (n / p ^ r) % p = n / p ^ r := Nat.div_add_mod (n / p ^ r) p
  have hrem_lt : p ^ r * ((n / p ^ r) % p) + n % p ^ r < p ^ (r + 1) := by
    have ha : (n / p ^ r) % p + 1 ≤ p := Nat.mod_lt _ hp.pos
    have hb : n % p ^ r < p ^ r := Nat.mod_lt _ hpr
    rw [pow_succ]
    nlinarith
  have hdecomp : n = p ^ (r + 1) * ((n / p ^ r) / p) + (p ^ r * ((n / p ^ r) % p) + n % p ^ r) := by
    rw [pow_succ]
    nlinarith
  have hmod_eq : n % p ^ (r + 1) = p ^ r * ((n / p ^ r) % p) + n % p ^ r := by
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hmod_ge : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [hmod_eq, pow_succ]
    have hmul := Nat.mul_le_mul_left (p ^ r) hdig
    calc p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := hmul
      _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
      _ ≤ 2 * (p ^ r * (n / p ^ r % p) + n % p ^ r) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
  have hdiv : p ^ (r + 1) * (n / p ^ (r + 1)) + n % p ^ (r + 1) = n := Nat.div_add_mod n (p ^ (r + 1))
  have hle : (2 * (n / p ^ (r + 1)) + 1) * p ^ (r + 1) ≤ 2 * n := by nlinarith
  have := (Nat.le_div_iff_mul_le hp1).mpr hle
  omega
