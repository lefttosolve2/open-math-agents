import OMAReductions.R_Erdos396_erdos_396_R2

/-!
Step Erdos396.erdos_396.R2.H1: smooth progression handling small prime powers for central binomials.
Credit: @SlipstreamAI
-/

namespace OMA.P_Erdos396_R2_H1

lemma factorization_factorial_eq_sum {p m b : ℕ} (hp : p.Prime) (hb : Nat.log p m < b) :
    (Nat.factorial m).factorization p = ∑ j ∈ Finset.Ico 1 b, m / p ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial hb]

lemma div_two_mul_sub {n q : ℕ} (hq : 0 < q) :
    2 * (n / q) + (if q ≤ 2 * (n % q) then 1 else 0) ≤ (2 * n) / q := by
  have hdiv : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have h2n : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    calc
      2 * n = 2 * (q * (n / q) + n % q) := by rw [← hdiv]
      _ = q * (2 * (n / q)) + 2 * (n % q) := by ring
  rw [h2n, Nat.mul_add_div hq]
  apply Nat.add_le_add_left
  split_ifs with h
  · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa using h)
  · exact Nat.zero_le _

lemma kummer_carry_le (p n : ℕ) (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      (Nat.centralBinom n).factorization p := by
  let b := Nat.log p (2 * n) + 1
  have hb2 : Nat.log p (2 * n) < b := Nat.lt_succ_self _
  have hbn : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb2
  have hcb : (Nat.centralBinom n).factorization p + 2 * (Nat.factorial n).factorization p =
      (Nat.factorial (2 * n)).factorization p := by
    have hmul : Nat.centralBinom n * (Nat.factorial n * Nat.factorial n) = Nat.factorial (2 * n) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at h
      simpa [mul_assoc] using h
    have hpos1 : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
    have hpos2 : Nat.factorial n ≠ 0 := Nat.factorial_ne_zero n
    have hfac := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul hpos1 (mul_ne_zero hpos2 hpos2),
      Nat.factorization_mul hpos2 hpos2] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac
    omega
  rw [factorization_factorial_eq_sum hp hb2, factorization_factorial_eq_sum hp hbn] at hcb
  have hIcc : Finset.Icc 1 (Nat.log p (2 * n)) = Finset.Ico 1 b := rfl
  rw [hIcc]
  have hcard :
      ((Finset.Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card =
        ∑ j ∈ Finset.Ico 1 b, if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    rw [Finset.sum_boole]
    simp
  rw [hcard]
  have hsum :
      2 * (∑ j ∈ Finset.Ico 1 b, n / p ^ j) +
        (∑ j ∈ Finset.Ico 1 b, if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) ≤
        ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => div_two_mul_sub (pow_pos hp.pos j)
  omega

lemma factorization_sub_eq_of_pow_dvd {p e a b : ℕ} (hp : p.Prime)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a < p ^ e) (hdvd : p ^ e ∣ a + b) :
    b.factorization p = a.factorization p := by
  set v := a.factorization p
  have hva : p ^ v ∣ a := Nat.ordProj_dvd a p
  have hvlt : v < e := by
    by_contra hge
    have hpe : p ^ e ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
    have hle : p ^ v ≤ a := Nat.le_of_dvd ha0 hva
    omega
  have hvdvd_ab : p ^ v ∣ a + b := (Nat.pow_dvd_pow p (by omega : v ≤ e)).trans hdvd
  have hvb : p ^ v ∣ b := (Nat.dvd_add_right hva).mp hvdvd_ab
  have hge : v ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb0.ne').mp hvb
  have hnot : ¬ p ^ (v + 1) ∣ b := by
    intro hvb1
    have h1 : p ^ (v + 1) ∣ a + b := (Nat.pow_dvd_pow p (by omega : v + 1 ≤ e)).trans hdvd
    have hva1 : p ^ (v + 1) ∣ a := (Nat.dvd_add_left hvb1).mp h1
    have hle := (hp.pow_dvd_iff_le_factorization ha0.ne').mp hva1
    omega
  have hlt : b.factorization p < v + 1 := by
    by_contra hge1
    exact hnot ((hp.pow_dvd_iff_le_factorization hb0.ne').mpr (by omega))
  omega

lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

lemma factorization_factorial_eq_sum_range (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih, add_comm]

lemma centralBinom_factorization_ge_of_pow_dvd {p e n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hdvd : p ^ e ∣ n + 1) :
    e ≤ (Nat.centralBinom n).factorization p := by
  have hpe_le : p ^ e ≤ 2 * n := by
    have hle : p ^ e ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have he_log : e ≤ Nat.log p (2 * n) := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpe_le
  have hsub : Finset.Icc 1 e ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, hj.2.trans he_log⟩, ?_⟩
    have hjdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hj.2).trans hdvd
    obtain ⟨q, hq⟩ := hjdvd
    have hqpos : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq
      · omega
    have hpj2 : 2 ≤ p ^ j := by
      have h1 : 2 ^ 1 ≤ p ^ j := (Nat.pow_le_pow_left hp.two_le 1).trans (Nat.pow_le_pow_right hp.pos hj.1)
      simpa using h1
    have hne : n = p ^ j * (q - 1) + (p ^ j - 1) := by
      have hmul : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
        calc
          p ^ j * (q - 1) + p ^ j = p ^ j * ((q - 1) + 1) := by ring
          _ = p ^ j * q := by rw [Nat.sub_add_cancel hqpos]
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hne, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  have hcard : e ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have h1 := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using h1
  exact hcard.trans (kummer_carry_le p n hp)

lemma solve_H1 : OMA.R_Erdos396_erdos_396_R2.H1 := by
  intro k B hB hkB
  let S := (Finset.Icc 2 B).filter Nat.Prime
  let e := (k + 1).factorial + k + 2
  let M := ∏ q ∈ S, q ^ e
  have h2S : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hB⟩, Nat.prime_two⟩
  have hMpos : 0 < M := Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos e
  have h2eM : 2 ^ e ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ e) h2S
  have hk2e : k + 1 < 2 ^ e := lt_of_lt_of_le (Nat.lt_two_pow_self (n := k + 1))
    (Nat.pow_le_pow_right (by norm_num) (by dsimp [e]; omega))
  have hkM : k + 1 < M := lt_of_lt_of_le hk2e (Nat.le_of_dvd hMpos h2eM)
  refine ⟨M, hkM, ?_, ?_⟩
  · intro p hp hpM
    obtain ⟨q, hqS, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpM
    have hqprime : q.Prime := (Finset.mem_filter.mp hqS).2
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq'
    subst heq
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hqS).1).2
  · intro t p hp hpB
    dsimp only
    set n := M * (t + 1) - 1
    have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hn_ge : k + 1 ≤ n := by omega
    have hn1 : n + 1 = M * (t + 1) := by omega
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpB⟩, hp⟩
    have hpeM : p ^ e ∣ M := Finset.dvd_prod_of_mem (fun q => q ^ e) hpS
    have hpen : p ^ e ∣ n + 1 := by rw [hn1]; exact hpeM.mul_right (t + 1)
    have hcb : e ≤ n.centralBinom.factorization p :=
      centralBinom_factorization_ge_of_pow_dvd hp (by omega) hpen
    have hdesc : (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
      rw [factorization_descFactorial_eq_sum hn_ge p, factorization_factorial_eq_sum_range (k + 1) p]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hpe : i + 1 < p ^ e := by
        have h2pe : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        omega
      have hab : (i + 1) + (n - i) = n + 1 := by omega
      exact factorization_sub_eq_of_pow_dvd hp (by omega) (by omega) hpe (hab.symm ▸ hpen)
    have hfac_le : ((k + 1).factorial).factorization p ≤ (k + 1).factorial := by
      have hpow_le : p ^ (((k + 1).factorial).factorization p) ≤ (k + 1).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.ordProj_dvd _ p)
      have hlt : ((k + 1).factorial).factorization p < p ^ (((k + 1).factorial).factorization p) :=
        Nat.lt_pow_self hp.one_lt
      omega
    rw [hdesc]
    exact (hfac_le.trans (by dsimp [e]; omega)).trans hcb

end OMA.P_Erdos396_R2_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 :=
  OMA.P_Erdos396_R2_H1.solve_H1
