import OMAStatements.S_oeis_a131883

open OMA.S_oeis_a131883

namespace OEISA131883

private lemma prime_pow_le_totient_sq {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
  rw [Nat.totient_prime_pow hp hk, mul_pow, ← pow_mul]
  have hsq : p ≤ (p - 1) ^ 2 := by
    have h1 : 2 ≤ p - 1 := by omega
    have h2 : p = (p - 1) + 1 := by omega
    nlinarith
  have hexp : k ≤ (k - 1) * 2 + 1 := by omega
  calc
    p ^ k ≤ p ^ ((k - 1) * 2 + 1) := Nat.pow_le_pow_right hp.pos hexp
    _ = p ^ ((k - 1) * 2) * p := by rw [pow_succ]
    _ ≤ p ^ ((k - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hsq

private lemma odd_le_totient_sq : ∀ b : ℕ, 1 ≤ b → ¬ 2 ∣ b → b ≤ (Nat.totient b) ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hodd
    rcases eq_or_lt_of_le hb with rfl | hb1
    · simp
    · let p := b.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ b := Nat.minFac_dvd b
      have hp3 : 3 ≤ p := by
        have h2 : 2 ≤ p := hp.two_le
        have hne : p ≠ 2 := by
          intro heq
          apply hodd
          rwa [← heq]
        omega
      let k := b.factorization p
      have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization (by omega)).mp hpdvd
      let u := p ^ k
      let v := b / u
      have hudvd : u ∣ b := Nat.ordProj_dvd b p
      have huv : u * v = b := Nat.mul_div_cancel' hudvd
      have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at huv
        omega
      have hv_odd : ¬ 2 ∣ v := by
        intro h2v
        exact hodd (dvd_trans h2v (Nat.div_dvd_of_dvd hudvd))
      have hu_ge : 3 ≤ u := le_trans hp3 (Nat.le_self_pow (by omega) p)
      have hv_lt : v < b := by nlinarith
      have hcop : Nat.Coprime u v :=
        (Nat.coprime_ordCompl hp (by omega)).pow_left k
      have hu_le : u ≤ (Nat.totient u) ^ 2 := prime_pow_le_totient_sq hp hp3 hk
      have hv_le : v ≤ (Nat.totient v) ^ 2 := ih v hv_lt hv_pos hv_odd
      calc
        b = u * v := huv.symm
        _ ≤ (Nat.totient u) ^ 2 * (Nat.totient v) ^ 2 := Nat.mul_le_mul hu_le hv_le
        _ = (Nat.totient u * Nat.totient v) ^ 2 := by rw [mul_pow]
        _ = (Nat.totient (u * v)) ^ 2 := by rw [Nat.totient_mul hcop]
        _ = (Nat.totient b) ^ 2 := by rw [huv]

private lemma two_pow_le_two_mul_totient_sq (r : ℕ) :
    2 ^ r ≤ 2 * (Nat.totient (2 ^ r)) ^ 2 := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos r)]
    simp only [Nat.succ_sub_one, mul_one]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    rw [pow_succ', sq]
    nlinarith

private lemma self_le_two_mul_totient_sq {m : ℕ} (hm : 1 ≤ m) :
    m ≤ 2 * (Nat.totient m) ^ 2 := by
  let u := 2 ^ (m.factorization 2)
  let v := m / u
  have hudvd : u ∣ m := Nat.ordProj_dvd m 2
  have huv : u * v = m := Nat.mul_div_cancel' hudvd
  have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at huv
    omega
  have hv_odd : ¬ 2 ∣ v := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hcop : Nat.Coprime u v :=
    (Nat.coprime_ordCompl Nat.prime_two (by omega)).pow_left _
  have hu_le : u ≤ 2 * (Nat.totient u) ^ 2 := two_pow_le_two_mul_totient_sq _
  have hv_le : v ≤ (Nat.totient v) ^ 2 := odd_le_totient_sq v hv_pos hv_odd
  calc
    m = u * v := huv.symm
    _ ≤ (2 * (Nat.totient u) ^ 2) * (Nat.totient v) ^ 2 := Nat.mul_le_mul hu_le hv_le
    _ = 2 * ((Nat.totient u * Nat.totient v) ^ 2) := by ring
    _ = 2 * (Nat.totient (u * v)) ^ 2 := by rw [Nat.totient_mul hcop]
    _ = 2 * (Nat.totient m) ^ 2 := by rw [huv]

private lemma bddAbove_totient_eq {t : ℕ} (ht : 1 ≤ t) :
    BddAbove {m : ℕ | Nat.totient m = t} := by
  refine ⟨2 * t ^ 2, ?_⟩
  intro m hm
  change Nat.totient m = t at hm
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hmz : m = 0 := by omega
    rw [hmz, Nat.totient_zero] at hm
    omega
  have hle := self_le_two_mul_totient_sq hm_pos
  rwa [hm] at hle

private lemma le_M {m t : ℕ} (ht : 1 ≤ t) (hm : Nat.totient m = t) : m ≤ M t :=
  le_csSup (bddAbove_totient_eq ht) hm

private lemma totient_M_eq {t : ℕ} (ht : 1 ≤ t) (hM : 0 < M t) : Nat.totient (M t) = t := by
  have hne : {m : ℕ | Nat.totient m = t}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : M t = 0 := by simp [M, hemp]
    omega
  exact Nat.sSup_mem hne (bddAbove_totient_eq ht)

private lemma two_le_M_one : 2 ≤ M 1 :=
  le_M le_rfl (by decide)

private lemma a_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {v : ℕ | ∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.totient k = v}.Nonempty :=
  ⟨Nat.totient (2 * n), 2 * n, by omega, le_rfl, rfl⟩

private lemma a_mem {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.totient k = a n :=
  Nat.sInf_mem (a_set_nonempty hn)

private lemma a_le {n k : ℕ} (h1 : n + 1 ≤ k) (h2 : k ≤ 2 * n) : a n ≤ Nat.totient k :=
  Nat.sInf_le ⟨k, h1, h2, rfl⟩

private lemma le_a {n c : ℕ} (hn : 1 ≤ n)
    (hc : ∀ k : ℕ, n + 1 ≤ k → k ≤ 2 * n → c ≤ Nat.totient k) : c ≤ a n := by
  obtain ⟨k, h1, h2, hk⟩ := a_mem hn
  rw [← hk]
  exact hc k h1 h2

private lemma one_le_a {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  obtain ⟨k, h1, -, hk⟩ := a_mem hn
  rw [← hk]
  exact Nat.totient_pos.mpr (by omega)

private lemma totient_mul_prime_ge {p q : ℕ} (hp : p.Prime) :
    (p - 1) * Nat.totient q ≤ Nat.totient (p * q) := by
  by_cases hpd : p ∣ q
  · rw [Nat.totient_mul_of_prime_of_dvd hp hpd]
    exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  · have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpd
    rw [Nat.totient_mul hcop, Nat.totient_prime hp]

private lemma a_step (n : ℕ) (hn : 1 ≤ n) : a n ≤ a (n + 1) := by
  obtain ⟨m, hm1, hm2, hm⟩ := a_mem (by omega : 1 ≤ n + 1)
  rw [← hm]
  by_cases hm_le : m ≤ 2 * n
  · exact a_le (by omega) hm_le
  · have hcases : m = 2 * n + 1 ∨ m = 2 * n + 2 := by omega
    rcases hcases with rfl | rfl
    · let p := (2 * n + 1).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ 2 * n + 1 := Nat.minFac_dvd (2 * n + 1)
      have hp_odd : ¬ 2 ∣ p := by
        intro h2p
        have h2m : 2 ∣ 2 * n + 1 := dvd_trans h2p hpdvd
        omega
      have hp3 : 3 ≤ p := by
        have h2 : 2 ≤ p := hp.two_le
        have hne : p ≠ 2 := fun h => hp_odd (h ▸ dvd_rfl)
        omega
      let q := (2 * n + 1) / p
      have hpq : p * q = 2 * n + 1 := Nat.mul_div_cancel' hpdvd
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hqz => by
        rw [hqz, mul_zero] at hpq
        omega
      have hq_odd : ¬ 2 ∣ q := by
        intro h2q
        have h2m : 2 ∣ 2 * n + 1 := by
          rw [← hpq]
          exact dvd_mul_of_dvd_right h2q p
        omega
      let r := Nat.log 2 p
      have hr_pos : 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
      have h2r_le : 2 ^ r ≤ p := Nat.pow_log_le_self 2 (by omega)
      have h2r_ne : 2 ^ r ≠ p := by
        intro heq
        apply hp_odd
        rw [← heq]
        exact dvd_pow_self 2 (by omega)
      have h2r_lt : 2 ^ r < p := lt_of_le_of_ne h2r_le h2r_ne
      have hp_lt : p < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      let k := 2 ^ r * q
      have hk1 : n + 1 ≤ k := by
        have hmul : p * q < 2 ^ (r + 1) * q := Nat.mul_lt_mul_of_pos_right hp_lt hq_pos
        rw [pow_succ', mul_assoc, hpq] at hmul
        change n + 1 ≤ 2 ^ r * q
        omega
      have hk2 : k ≤ 2 * n := by
        have hmul : 2 ^ r * q < p * q := Nat.mul_lt_mul_of_pos_right h2r_lt hq_pos
        rw [hpq] at hmul
        change 2 ^ r * q ≤ 2 * n
        omega
      have hcop : Nat.Coprime (2 ^ r) q :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hq_odd).pow_left r
      have hphi_k : Nat.totient k = 2 ^ (r - 1) * Nat.totient q := by
        change Nat.totient (2 ^ r * q) = _
        rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hr_pos]
        norm_num
      have h2rm1_le : 2 ^ (r - 1) ≤ p - 1 := by
        have hle : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le r 1)
        omega
      have hphi_le : Nat.totient k ≤ Nat.totient (2 * n + 1) := by
        rw [hphi_k, ← hpq]
        exact le_trans (Nat.mul_le_mul_right _ h2rm1_le) (totient_mul_prime_ge hp)
      exact le_trans (a_le hk1 hk2) hphi_le
    · calc
        a n ≤ Nat.totient (n + 1) := a_le le_rfl (by omega)
        _ ≤ Nat.totient (2 * n + 2) :=
          Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
            (Nat.totient_dvd_of_dvd ⟨2, by omega⟩)

private lemma a_mono {n n' : ℕ} (hn : 1 ≤ n) (hle : n ≤ n') : a n ≤ a n' := by
  induction hle with
  | refl => exact le_rfl
  | @step m hnm ih => exact le_trans ih (a_step m (le_trans hn hnm))

end OEISA131883

theorem OMA.solution : type_of% @OMA.S_oeis_a131883.main := by
  refine ⟨OEISA131883.a_step, ?_⟩
  ext v
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨OEISA131883.one_le_a hn, fun k hk hkv => ?_⟩
    obtain ⟨m0, hm0_1, -, hm0_phi⟩ := OEISA131883.a_mem hn
    have hMv : n + 1 ≤ M (a n) := le_trans hm0_1 (OEISA131883.le_M (OEISA131883.one_le_a hn) hm0_phi)
    suffices hMk : M k ≤ n by omega
    by_contra hgt
    push Not at hgt
    have hphi_Mk : Nat.totient (M k) = k := OEISA131883.totient_M_eq hk (by omega)
    have h1 : a n ≤ a (M k - 1) := OEISA131883.a_mono hn (by omega)
    have h2 : a (M k - 1) ≤ Nat.totient (M k) := OEISA131883.a_le (by omega) (by omega)
    omega
  · rintro ⟨ht, hmax⟩
    have h2Mt : 2 ≤ M v := by
      rcases eq_or_lt_of_le ht with rfl | h1v
      · exact OEISA131883.two_le_M_one
      · have hlt := hmax 1 le_rfl h1v
        have h2 := OEISA131883.two_le_M_one
        omega
    refine ⟨M v - 1, by omega, le_antisymm ?_ ?_⟩
    · have hphi : Nat.totient (M v) = v := OEISA131883.totient_M_eq ht (by omega)
      have hle : a (M v - 1) ≤ Nat.totient (M v) := OEISA131883.a_le (by omega) (by omega)
      rwa [hphi] at hle
    · refine OEISA131883.le_a (by omega) (fun m hm1 _ => ?_)
      have hk1 : 1 ≤ Nat.totient m := Nat.totient_pos.mpr (by omega)
      have hMv_le : M v ≤ M (Nat.totient m) := le_trans (by omega) (OEISA131883.le_M hk1 rfl)
      by_contra hlt
      push Not at hlt
      have hltM := hmax (Nat.totient m) hk1 hlt
      omega
