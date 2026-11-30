import OMAStatements.S_oeis_a381015

namespace OMA.A381015Proof

open OMA.S_oeis_a381015

lemma tower_lt (a h : ℕ) (ha : 1 < a) : tower a h < tower a (h + 1) := Nat.lt_pow_self ha

lemma tower_odd (a h : ℕ) (ha : ¬ 2 ∣ a) : Odd (tower a h) := by
  induction h with
  | zero => simp [tower]
  | succ h ih =>
    show Odd (a ^ tower a h)
    exact Odd.pow (Nat.odd_iff.mpr (by omega))

lemma D_succ (a h : ℕ) (ha : 1 < a) :
    tower a (h + 2) - tower a (h + 1) =
      a ^ tower a h * (a ^ (tower a (h + 1) - tower a h) - 1) := by
  have hlt := tower_lt a h ha
  show a ^ tower a (h + 1) - a ^ tower a h = _
  rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hlt.le]

lemma v5_D (a : ℕ) (ha : 1 < a) (h5a : ¬ 5 ∣ a) (h5 : 5 ∣ a - 1) (h : ℕ) :
    padicValNat 5 (tower a (h + 1) - tower a h) = (h + 1) * padicValNat 5 (a - 1) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  induction h with
  | zero => simp [tower]
  | succ h ih =>
    rw [D_succ a h ha]
    have hD : tower a (h + 1) - tower a h ≠ 0 := Nat.sub_ne_zero_of_lt (tower_lt a h ha)
    have hpow : a ^ (tower a (h + 1) - tower a h) - 1 ≠ 0 := by
      have : 1 < a ^ (tower a (h + 1) - tower a h) := Nat.one_lt_pow hD ha
      omega
    have h0 : padicValNat 5 (a ^ tower a h) = 0 := padicValNat.eq_zero_of_not_dvd
      (fun hd => h5a ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow hd))
    rw [padicValNat.mul (pow_ne_zero _ (by omega)) hpow, h0, zero_add]
    have := padicValNat.pow_sub_pow (p := 5) (x := a) (y := 1) (by decide) ha
      (by simpa using h5) h5a hD
    rw [one_pow] at this
    rw [this, ih]
    ring

lemma v2_D (a : ℕ) (ha : 1 < a) (h2a : ¬ 2 ∣ a) (h : ℕ) :
    padicValNat 2 (tower a (h + 2) - tower a (h + 1)) + 1 =
      padicValNat 2 (a + 1) + padicValNat 2 (a - 1) +
        padicValNat 2 (tower a (h + 1) - tower a h) := by
  rw [D_succ a h ha]
  have hD : tower a (h + 1) - tower a h ≠ 0 := Nat.sub_ne_zero_of_lt (tower_lt a h ha)
  have hpow : a ^ (tower a (h + 1) - tower a h) - 1 ≠ 0 := by
    have : 1 < a ^ (tower a (h + 1) - tower a h) := Nat.one_lt_pow hD ha
    omega
  have h0 : padicValNat 2 (a ^ tower a h) = 0 := padicValNat.eq_zero_of_not_dvd
    (fun hd => h2a (Nat.prime_two.dvd_of_dvd_pow hd))
  rw [padicValNat.mul (pow_ne_zero _ (by omega)) hpow, h0, zero_add]
  have hev : Even (tower a (h + 1) - tower a h) :=
    Nat.Odd.sub_odd (tower_odd a (h + 1) h2a) (tower_odd a h h2a)
  exact padicValNat.pow_two_sub_one ha h2a hD hev

lemma v2_D_ge (a : ℕ) (ha : 1 < a) (h2a : ¬ 2 ∣ a) (h : ℕ) :
    (h + 1) * padicValNat 2 (a - 1) ≤ padicValNat 2 (tower a (h + 1) - tower a h) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hplus : 1 ≤ padicValNat 2 (a + 1) :=
    one_le_padicValNat_of_dvd (by omega) (by omega)
  induction h with
  | zero => simp [tower]
  | succ h ih =>
    have := v2_D a ha h2a h
    show (h + 2) * padicValNat 2 (a - 1) ≤ padicValNat 2 (tower a (h + 2) - tower a (h + 1))
    linarith

lemma v2_D_eq (a : ℕ) (ha : 1 < a) (h2a : ¬ 2 ∣ a) (h1 : padicValNat 2 (a + 1) = 1) (h : ℕ) :
    padicValNat 2 (tower a (h + 1) - tower a h) = (h + 1) * padicValNat 2 (a - 1) := by
  induction h with
  | zero => simp [tower]
  | succ h ih =>
    have := v2_D a ha h2a h
    show padicValNat 2 (tower a (h + 2) - tower a (h + 1)) = (h + 2) * padicValNat 2 (a - 1)
    rw [h1, ih] at this
    linarith

lemma v2_ten_pow (n : ℕ) : padicValNat 2 (10 ^ n) = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h10 : padicValNat 2 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, padicValNat.mul (a := 2) (b := 5) (by norm_num)
      (by norm_num), padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5)]
  rw [padicValNat.pow (p := 2) 10 n, h10, mul_one]

lemma v5_ten_pow (n : ℕ) : padicValNat 5 (10 ^ n) = n := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h10 : padicValNat 5 10 = 1 := by
    rw [show (10 : ℕ) = 5 * 2 by norm_num, padicValNat.mul (a := 5) (b := 2) (by norm_num)
      (by norm_num), padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2)]
  rw [padicValNat.pow (p := 5) 10 n, h10, mul_one]

lemma u5 (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 5 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 5 n := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : 5 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
  have hx : ¬ 5 ∣ 10 ^ n + 1 := by omega
  have hx1 : 1 < 10 ^ n + 1 := by
    have : 0 < 10 ^ n := by positivity
    omega
  have key := padicValNat.pow_sub_pow (p := 5) (x := 10 ^ n + 1) (y := 1) (by decide) hx1
    (by simpa using h5) hx (n := n) (by omega)
  rw [one_pow, Nat.add_sub_cancel, v5_ten_pow] at key
  exact key

lemma u2 (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 ((10 ^ n + 1) ^ n - 1) = n + padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
  have hx : ¬ 2 ∣ 10 ^ n + 1 := by omega
  rcases Nat.even_or_odd n with hev | hodd
  · have hn2 : 2 ≤ n := by
      obtain ⟨k, hk⟩ := hev
      omega
    have hx1 : 1 < 10 ^ n + 1 := by
      have : 0 < 10 ^ n := by positivity
      omega
    have key := padicValNat.pow_two_sub_one (x := 10 ^ n + 1) (n := n) hx1 hx (by omega) hev
    have hplus : padicValNat 2 (10 ^ n + 1 + 1) = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
      rw [show 10 ^ (2 + m) + 1 + 1 = 2 * (50 * 10 ^ m + 1) by ring,
        padicValNat.mul (a := 2) (b := 50 * 10 ^ m + 1) (by norm_num) (by omega), padicValNat_self,
        padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 50 * 10 ^ m + 1)]
    rw [hplus, Nat.add_sub_cancel, v2_ten_pow] at key
    omega
  · have hgeom := geom_sum_mul_add (10 ^ n) n
    have hSodd : ¬ 2 ∣ ∑ i ∈ Finset.range n, (10 ^ n + 1) ^ i := by
      have hmod : (∑ i ∈ Finset.range n, (10 ^ n + 1) ^ i) % 2 = 1 := by
        rw [Finset.sum_nat_mod]
        have hterm : ∀ i ∈ Finset.range n, (10 ^ n + 1) ^ i % 2 = 1 := by
          intro i _
          have hx2 : (10 ^ n + 1) % 2 = 1 := by omega
          rw [Nat.pow_mod, hx2]
          simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        exact Nat.odd_iff.mp hodd
      omega
    have hS0 : ∑ i ∈ Finset.range n, (10 ^ n + 1) ^ i ≠ 0 := by
      intro h0
      rw [h0] at hSodd
      exact hSodd (dvd_zero 2)
    have hn2 : ¬ 2 ∣ n := by
      obtain ⟨k, hk⟩ := hodd
      omega
    rw [← hgeom, Nat.add_sub_cancel,
      padicValNat.mul (a := ∑ i ∈ Finset.range n, (10 ^ n + 1) ^ i) (b := 10 ^ n) hS0
        (by positivity),
      padicValNat.eq_zero_of_not_dvd hSodd, v2_ten_pow, padicValNat.eq_zero_of_not_dvd hn2]
    omega

lemma v2_a_plus (n : ℕ) (hn : 2 ≤ n) : padicValNat 2 ((10 ^ n + 1) ^ n + 1) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : 4 ∣ 10 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    exact Dvd.dvd.mul_right (by norm_num) _
  have hmod : (10 ^ n + 1) ^ n % 4 = 1 := by
    have hx4 : (10 ^ n + 1) % 4 = 1 := by omega
    rw [Nat.pow_mod, hx4]
    simp
  have hq : (10 ^ n + 1) ^ n + 1 = 2 * (((10 ^ n + 1) ^ n + 1) / 2) := by omega
  rw [hq, padicValNat.mul (a := 2) (b := ((10 ^ n + 1) ^ n + 1) / 2) (by norm_num) (by omega),
    padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ ((10 ^ n + 1) ^ n + 1) / 2)]

lemma speed (n : ℕ) (hn : 1 ≤ n) (h : ℕ) :
    agreeingDigits ((10 ^ n + 1) ^ n) h = (h + 1) * (n + trailingZeros n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hx1 : 1 < 10 ^ n + 1 := by
    have : 0 < 10 ^ n := by positivity
    omega
  have hx2 : ¬ 2 ∣ 10 ^ n + 1 := by
    have h2 : 2 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
    omega
  have hx5 : ¬ 5 ∣ 10 ^ n + 1 := by
    have h5 : 5 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
    omega
  have ha : 1 < (10 ^ n + 1) ^ n := Nat.one_lt_pow (by omega) hx1
  have h2a : ¬ 2 ∣ (10 ^ n + 1) ^ n := fun hd => hx2 (Nat.prime_two.dvd_of_dvd_pow hd)
  have h5a : ¬ 5 ∣ (10 ^ n + 1) ^ n :=
    fun hd => hx5 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow hd)
  have hu5 := u5 n hn
  have hu2 := u2 n hn
  have h5 : 5 ∣ (10 ^ n + 1) ^ n - 1 := dvd_of_one_le_padicValNat (by omega)
  have hD5 := v5_D _ ha h5a h5 h
  have hD2 := v2_D_ge _ ha h2a h
  rw [hu5] at hD5
  rw [hu2] at hD2
  have e2 : ∀ m : ℕ, m.factorization 2 = padicValNat 2 m :=
    fun m => Nat.factorization_def m Nat.prime_two
  have e5 : ∀ m : ℕ, m.factorization 5 = padicValNat 5 m :=
    fun m => Nat.factorization_def m (by norm_num)
  show min ((tower ((10 ^ n + 1) ^ n) (h + 1) - tower ((10 ^ n + 1) ^ n) h).factorization 2)
      ((tower ((10 ^ n + 1) ^ n) (h + 1) - tower ((10 ^ n + 1) ^ n) h).factorization 5) =
      (h + 1) * (n + min (n.factorization 2) (n.factorization 5))
  rw [e2, e5, e2, e5]
  rcases (by omega : n = 1 ∨ 2 ≤ n) with hn1 | hn2
  · subst hn1
    simp only [padicValNat_one_right, add_zero, min_self, mul_one] at hD5 hD2 ⊢
    rw [hD5]
    exact min_eq_right hD2
  · have hD2' := v2_D_eq _ ha h2a (v2_a_plus n hn2) h
    rw [hu2] at hD2'
    rw [hD2', hD5, Nat.mul_min_mul_left, Nat.add_min_add_left]

lemma not_pow_prime (n : ℕ) (hn : 1 ≤ n) (p c : ℕ) (hp : p.Prime) : 10 ^ n + 1 ≠ c ^ p := by
  intro heq
  by_cases hp23 : p = 2 ∨ p = 3
  · have h9 : (10 ^ n + 1) % 9 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    rw [heq, Nat.pow_mod] at h9
    have hr : c % 9 < 9 := Nat.mod_lt _ (by norm_num)
    generalize c % 9 = r at h9 hr
    rcases hp23 with rfl | rfl
    · have key : ∀ r : ℕ, r < 9 → r ^ 2 % 9 ≠ 2 := by decide
      exact key r hr h9
    · have key : ∀ r : ℕ, r < 9 → r ^ 3 % 9 ≠ 2 := by decide
      exact key r hr h9
  · have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := by
        rintro rfl
        norm_num at hp
      omega
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    have hc2 : 2 ≤ c := by
      by_contra hc
      have hle : c ^ p ≤ 1 := by
        calc c ^ p ≤ 1 ^ p := Nat.pow_le_pow_left (by omega) p
          _ = 1 := one_pow p
      have : 0 < 10 ^ n := by positivity
      omega
    obtain ⟨y, rfl⟩ : ∃ y, c = y + 1 := ⟨c - 1, by omega⟩
    have hgeom := geom_sum_mul_add y p
    have hprod : (∑ i ∈ Finset.range p, (y + 1) ^ i) * y = 10 ^ n :=
      Nat.add_right_cancel (hgeom.trans heq.symm)
    have h2pow : 2 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
    have hy_even : 2 ∣ y := by
      by_contra hy
      have h2c : 2 ∣ (y + 1) ^ p := dvd_pow (by omega : 2 ∣ y + 1) (by omega : p ≠ 0)
      rw [← heq] at h2c
      omega
    have hΦodd : ¬ 2 ∣ ∑ i ∈ Finset.range p, (y + 1) ^ i := by
      have hmod : (∑ i ∈ Finset.range p, (y + 1) ^ i) % 2 = 1 := by
        rw [Finset.sum_nat_mod]
        have hterm : ∀ i ∈ Finset.range p, (y + 1) ^ i % 2 = 1 := by
          intro i _
          have hy2 : (y + 1) % 2 = 1 := by omega
          rw [Nat.pow_mod, hy2]
          simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        exact Nat.odd_iff.mp hpodd
      omega
    have h2n_dvd : 2 ^ n ∣ y := by
      have h1 : 2 ^ n ∣ (∑ i ∈ Finset.range p, (y + 1) ^ i) * y := by
        rw [hprod, show (10 : ℕ) ^ n = 2 ^ n * 5 ^ n by rw [← mul_pow]; norm_num]
        exact dvd_mul_right _ _
      have hcop : Nat.Coprime (2 ^ n) (∑ i ∈ Finset.range p, (y + 1) ^ i) :=
        Nat.Coprime.pow_left n ((Nat.prime_two.coprime_iff_not_dvd).mpr hΦodd)
      exact hcop.dvd_of_dvd_mul_left h1
    have hy0 : 0 < y := by omega
    have hy_ge : 2 ^ n ≤ y := Nat.le_of_dvd hy0 h2n_dvd
    have hΦ_ge : (y + 1) ^ 4 ≤ ∑ i ∈ Finset.range p, (y + 1) ^ i :=
      Finset.single_le_sum (f := fun i => (y + 1) ^ i) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have h1 : y ^ 5 < (∑ i ∈ Finset.range p, (y + 1) ^ i) * y := by
      calc y ^ 5 = y ^ 4 * y := by ring
        _ < (y + 1) ^ 4 * y :=
          mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by norm_num)) hy0
        _ ≤ (∑ i ∈ Finset.range p, (y + 1) ^ i) * y := Nat.mul_le_mul_right _ hΦ_ge
    have h2 : 10 ^ n ≤ y ^ 5 := by
      calc 10 ^ n ≤ 32 ^ n := Nat.pow_le_pow_left (by norm_num) n
        _ = (2 ^ n) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ y ^ 5 := Nat.pow_le_pow_left hy_ge 5
    rw [hprod] at h1
    exact absurd h2 (not_le.mpr h1)

lemma not_pow (n : ℕ) (hn : 1 ≤ n) (m j : ℕ) (hj : 2 ≤ j) : 10 ^ n + 1 ≠ m ^ j := by
  intro heq
  have hp := Nat.minFac_prime (show j ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd j
  apply not_pow_prime n hn j.minFac (m ^ (j / j.minFac)) hp
  rw [heq, ← pow_mul, Nat.div_mul_cancel hdvd]

lemma exact_power (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} n := by
  refine ⟨⟨10 ^ n + 1, rfl⟩, ?_⟩
  rintro k ⟨m, hm⟩
  by_contra hk0
  have hk : n < k := by omega
  obtain ⟨c, hc, -⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : n ≠ 0)) hm
  have hg_le : n.gcd k ≤ n := Nat.gcd_le_left k (by omega)
  have hg_dvd : n.gcd k ∣ k := Nat.gcd_dvd_right n k
  have hq : 2 ≤ k / n.gcd k := by
    by_contra hlt
    have h1 : k / n.gcd k * n.gcd k ≤ 1 * n.gcd k := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.div_mul_cancel hg_dvd, one_mul] at h1
    omega
  exact not_pow n hn c (k / n.gcd k) hq hc

lemma tz_zero (n : ℕ) (hn : ¬ 10 ∣ n) : trailingZeros n = 0 := by
  unfold trailingZeros
  rw [Nat.factorization_def n Nat.prime_two, Nat.factorization_def n (by norm_num : Nat.Prime 5)]
  by_contra hne
  have h2 : 1 ≤ padicValNat 2 n := by omega
  have h5 : 1 ≤ padicValNat 5 n := by omega
  apply hn
  have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 5)
    (dvd_of_one_le_padicValNat h2) (dvd_of_one_le_padicValNat h5)
  simpa using this

end OMA.A381015Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a381015.main := by
  intro n hn
  have hs : OMA.S_oeis_a381015.HasConstantSpeed ((10 ^ n + 1) ^ n)
      (n + OMA.S_oeis_a381015.trailingZeros n) :=
    ⟨0, fun h _ => by
      rw [OMA.A381015Proof.speed n hn h, OMA.A381015Proof.speed n hn (h + 1)]
      ring⟩
  refine ⟨hs, fun h10 => ⟨OMA.A381015Proof.exact_power n hn, ?_⟩⟩
  rw [OMA.A381015Proof.tz_zero n h10, add_zero] at hs
  exact hs

