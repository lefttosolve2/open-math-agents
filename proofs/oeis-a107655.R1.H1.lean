import OMAReductions.R_oeis_a107655_R1

private def isPrime65537 (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 256).all (fun d => d * d > p || p % d != 0)

private theorem isPrime65537_sound {p : ℕ} (hp : p ≤ 65537) (h : isPrime65537 p = true) :
    p.Prime := by
  simp only [isPrime65537, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hm_dvd := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hm_ge2 : 2 ≤ p.minFac := hm_prime.two_le
  have hm_lt : p.minFac < 258 := by nlinarith
  have hm_mem : p.minFac ∈ List.range' 2 256 := List.mem_range'.mpr ⟨p.minFac - 2, by omega, by omega⟩
  have hc := h.2 p.minFac hm_mem
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hc with hgt | hne
  · omega
  · exact hne hmod

private def powMod (b e m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else if e = 0 then 1
  else
    let half := powMod b (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * (b % m)) % m

private theorem powMod_eq (b e m : ℕ) (hm : 1 < m) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    have hm' : ¬ m ≤ 1 := by omega
    rw [if_neg hm']
    by_cases he : e = 0
    · subst he
      simp [Nat.mod_eq_of_lt hm]
    · rw [if_neg he]
      have ihh := ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide))
      rw [ihh]
      have hsq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      by_cases he2 : e % 2 = 0
      · rw [if_pos he2, hsq]
        have hdecomp : 2 * (e / 2) = e := by omega
        rw [hdecomp]
      · rw [if_neg he2, hsq]
        rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_succ]
        have hdecomp : 2 * (e / 2) + 1 = e := by omega
        rw [hdecomp]

private theorem card_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := 0)
  have heq := hm.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_zero_apply] using heq

private theorem pocklington_2_3 (p a b u : ℕ) (hp : 1 < p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpm : p - 1 = 2 ^ a * 3 ^ b)
    (h1 : powMod u (p - 1) p = 1)
    (h2 : Nat.gcd (powMod u ((p - 1) / 2) p - 1) p = 1)
    (h3 : Nat.gcd (powMod u ((p - 1) / 3) p - 1) p = 1) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime hne1
  have hqdvd : q ∣ p := Nat.minFac_dvd p
  have : Fact q.Prime := ⟨hq⟩
  have hu1_mod : u ^ (p - 1) % p = 1 := by simpa [powMod_eq u (p - 1) p hp] using h1
  have hu1_pos : 1 ≤ u ^ (p - 1) := by
    by_contra h0
    have hz : u ^ (p - 1) = 0 := by omega
    rw [hz, Nat.zero_mod] at hu1_mod
    omega
  have hpdvd1 : p ∣ u ^ (p - 1) - 1 :=
    ⟨u ^ (p - 1) / p, by have := Nat.div_add_mod (u ^ (p - 1)) p; omega⟩
  have hqdvd1 : q ∣ u ^ (p - 1) - 1 := dvd_trans hqdvd hpdvd1
  have hzq1 : ((u : ZMod q) ^ (p - 1)) = 1 := by
    have hcast : ((u ^ (p - 1) - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd1
    rw [Nat.cast_sub hu1_pos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have hpm_pos : 0 < p - 1 := by
    rw [hpm]
    exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hu_ne : (u : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hpm_pos.ne'] at hzq1
    exact zero_ne_one hzq1
  let g : (ZMod q)ˣ := Units.mk0 (u : ZMod q) hu_ne
  have hg1 : g ^ (p - 1) = 1 := by
    ext
    simpa [g] using hzq1
  have hdvd : orderOf g ∣ 2 ^ a * 3 ^ b := by
    rw [← hpm]
    exact orderOf_dvd_of_pow_eq_one hg1
  have hnot2 : ¬ orderOf g ∣ 2 ^ (a - 1) * 3 ^ b := by
    intro hdiv
    have hdiv' : orderOf g ∣ (p - 1) / 2 := by
      have h2eq : (p - 1) / 2 = 2 ^ (a - 1) * 3 ^ b := by
        have ha1 : a = (a - 1) + 1 := by omega
        conv_lhs =>
          rw [hpm, ha1, pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (3 ^ b),
            ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
      simpa [h2eq] using hdiv
    have hgp : g ^ ((p - 1) / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv'
    have hup : (u : ZMod q) ^ ((p - 1) / 2) = 1 := by
      simpa [g] using congrArg Units.val hgp
    let r := u ^ ((p - 1) / 2) % p
    have hr_mod : u ^ ((p - 1) / 2) ≡ r [MOD p] := (Nat.mod_modEq _ _).symm
    have hr_zmod : (r : ZMod q) = 1 := by
      have hq_mod : (u : ZMod q) ^ ((p - 1) / 2) = (r : ZMod q) := by
        have := ZMod.natCast_eq_natCast_iff (u ^ ((p - 1) / 2)) r q
        simpa [Nat.cast_pow] using this.mpr (hr_mod.of_dvd hqdvd)
      rw [← hq_mod]
      simpa using hup
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hz : r = 0 := by omega
      rw [hz, Nat.cast_zero] at hr_zmod
      exact zero_ne_one hr_zmod
    have hqr : q ∣ r - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hr_pos, Nat.cast_one, hr_zmod, sub_self]
    have hpowr : powMod u ((p - 1) / 2) p = r := powMod_eq u ((p - 1) / 2) p hp
    rw [hpowr] at h2
    have hqgcd : q ∣ Nat.gcd (r - 1) p := Nat.dvd_gcd hqr hqdvd
    rw [h2] at hqgcd
    exact hq.not_dvd_one hqgcd
  have hnot3 : ¬ orderOf g ∣ 2 ^ a * 3 ^ (b - 1) := by
    intro hdiv
    have hdiv' : orderOf g ∣ (p - 1) / 3 := by
      have h3eq : (p - 1) / 3 = 2 ^ a * 3 ^ (b - 1) := by
        have hb1 : b = (b - 1) + 1 := by omega
        conv_lhs =>
          rw [hpm, hb1, pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
      simpa [h3eq] using hdiv
    have hgp : g ^ ((p - 1) / 3) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv'
    have hup : (u : ZMod q) ^ ((p - 1) / 3) = 1 := by
      simpa [g] using congrArg Units.val hgp
    let r := u ^ ((p - 1) / 3) % p
    have hr_mod : u ^ ((p - 1) / 3) ≡ r [MOD p] := (Nat.mod_modEq _ _).symm
    have hr_zmod : (r : ZMod q) = 1 := by
      have hq_mod : (u : ZMod q) ^ ((p - 1) / 3) = (r : ZMod q) := by
        have := ZMod.natCast_eq_natCast_iff (u ^ ((p - 1) / 3)) r q
        simpa [Nat.cast_pow] using this.mpr (hr_mod.of_dvd hqdvd)
      rw [← hq_mod]
      simpa using hup
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hz : r = 0 := by omega
      rw [hz, Nat.cast_zero] at hr_zmod
      exact zero_ne_one hr_zmod
    have hqr : q ∣ r - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hr_pos, Nat.cast_one, hr_zmod, sub_self]
    have hpowr : powMod u ((p - 1) / 3) p = r := powMod_eq u ((p - 1) / 3) p hp
    rw [hpowr] at h3
    have hqgcd : q ∣ Nat.gcd (r - 1) p := Nat.dvd_gcd hqr hqdvd
    rw [h3] at hqgcd
    exact hq.not_dvd_one hqgcd
  obtain ⟨d2, d3, hd2, hd3, hmul⟩ := Nat.dvd_mul.mp hdvd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd3
  have hia : i = a := by
    by_contra hne
    have hle : i ≤ a - 1 := by omega
    apply hnot2
    rw [← hmul]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hle) (Nat.pow_dvd_pow 3 hj)
  have hjb : j = b := by
    by_contra hne
    have hle : j ≤ b - 1 := by omega
    apply hnot3
    rw [← hmul]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hi) (Nat.pow_dvd_pow 3 hle)
  have hord_eq : orderOf g = p - 1 := by rw [← hmul, hia, hjb, hpm]
  have hlag : orderOf g ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq, hord_eq] at hlag
  have hq2 : 0 < q - 1 := by have := hq.two_le; omega
  have hle : p - 1 ≤ q - 1 := Nat.le_of_dvd hq2 hlag
  have hqle : q ≤ p := Nat.le_of_dvd (by omega) hqdvd
  have hqp : q = p := by omega
  rw [← hqp] at hnp
  exact hnp hq

private theorem p2_prime : Nat.Prime 2 := by decide
private theorem p3_prime : Nat.Prime 3 := by decide
private theorem p5_prime : Nat.Prime 5 := by decide
private theorem p17_prime : Nat.Prime 17 := by decide
private theorem p37_prime : Nat.Prime 37 := by decide
private theorem p257_prime : Nat.Prime 257 := isPrime65537_sound (by decide) (by decide +kernel)
private theorem p65537_prime : Nat.Prime 65537 := isPrime65537_sound (by decide) (by decide +kernel)

private theorem p11_prime : Nat.Prime 123834728449 :=
  pocklington_2_3 123834728449 21 10 7 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p13_prime : Nat.Prime 17832200896513 :=
  pocklington_2_3 17832200896513 25 12 19 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p15_prime : Nat.Prime 3851755393646593 :=
  pocklington_2_3 3851755393646593 28 15 5 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem totient_prod2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p * q).totient = (p - 1) * (q - 1) := by
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr fun h => hne (hq.eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one))]
  rw [Nat.totient_prime hp, Nat.totient_prime hq]

private theorem card_divisors_prod2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p * q).divisors.card = 4 := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h =>
    hne (hq.eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one)
  rw [card_divisors_mul_coprime hcop, hp.divisors, hq.divisors]
  simp [Finset.card_pair hp.ne_one.symm, Finset.card_pair hq.ne_one.symm]

private theorem case_prime {p n : ℕ} (hp : p.Prime) (ht : p - 1 = 2 ^ n) (hb : p < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  refine ⟨p, hp.one_lt, ?_, hb⟩
  rw [Nat.totient_prime hp, hp.divisors, Finset.card_pair hp.ne_one.symm, ht]

private theorem case_prod2 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ht : (p - 1) * (q - 1) = 4 ^ n) (hb : p * q < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  refine ⟨p * q, by nlinarith [hp.one_lt, hq.one_lt], ?_, hb⟩
  rw [totient_prod2 hp hq hne, card_divisors_prod2 hp hq hne, ht]

theorem OMA.solution : OMA.R_oeis_a107655_R1.H1 := by
  intro n hn1 hn17
  interval_cases n
  · exact case_prime p3_prime (by decide) (by decide)
  · exact case_prime p5_prime (by decide) (by decide)
  · exact case_prod2 p5_prime p17_prime (by decide) (by decide) (by decide)
  · exact case_prime p17_prime (by decide) (by decide)
  · exact case_prod2 p5_prime p257_prime (by decide) (by decide) (by decide)
  · exact case_prod2 p17_prime p257_prime (by decide) (by decide) (by decide)
  · refine ⟨3 * 17 * 65537, by decide, ?_, by decide⟩
    have hc1 : Nat.Coprime 3 17 := by decide
    have hc2 : Nat.Coprime (3 * 17) 65537 := by decide
    rw [Nat.totient_mul hc2, Nat.totient_mul hc1,
      Nat.totient_prime p3_prime, Nat.totient_prime p17_prime, Nat.totient_prime p65537_prime,
      card_divisors_mul_coprime hc2, card_divisors_mul_coprime hc1,
      p3_prime.divisors, p17_prime.divisors, p65537_prime.divisors]
    simp
  · exact case_prime p257_prime (by decide) (by decide)
  · exact case_prod2 p5_prime p65537_prime (by decide) (by decide) (by decide)
  · exact case_prod2 p17_prime p65537_prime (by decide) (by decide) (by decide)
  · refine ⟨2 * 3 ^ 2 * 123834728449, by decide, ?_, by decide⟩
    have hc1 : Nat.Coprime 2 (3 ^ 2) := by decide
    have hc2 : Nat.Coprime (2 * 3 ^ 2) 123834728449 := by decide
    rw [Nat.totient_mul hc2, Nat.totient_mul hc1,
      Nat.totient_prime p2_prime, Nat.totient_prime_pow p3_prime (by decide),
      Nat.totient_prime p11_prime,
      card_divisors_mul_coprime hc2, card_divisors_mul_coprime hc1,
      p2_prime.divisors, Nat.divisors_prime_pow p3_prime, p11_prime.divisors]
    simp
  · exact case_prod2 p257_prime p65537_prime (by decide) (by decide) (by decide)
  · refine ⟨2 * 3 ^ 2 * 17832200896513, by decide, ?_, by decide⟩
    have hc1 : Nat.Coprime 2 (3 ^ 2) := by decide
    have hc2 : Nat.Coprime (2 * 3 ^ 2) 17832200896513 := by decide
    rw [Nat.totient_mul hc2, Nat.totient_mul hc1,
      Nat.totient_prime p2_prime, Nat.totient_prime_pow p3_prime (by decide),
      Nat.totient_prime p13_prime,
      card_divisors_mul_coprime hc2, card_divisors_mul_coprime hc1,
      p2_prime.divisors, Nat.divisors_prime_pow p3_prime, p13_prime.divisors]
    simp
  · refine ⟨2 ^ 2 * 37 * 17832200896513, by decide, ?_, by decide⟩
    have hc1 : Nat.Coprime (2 ^ 2) 37 := by decide
    have hc2 : Nat.Coprime (2 ^ 2 * 37) 17832200896513 := by decide
    rw [Nat.totient_mul hc2, Nat.totient_mul hc1,
      Nat.totient_prime_pow p2_prime (by decide), Nat.totient_prime p37_prime,
      Nat.totient_prime p13_prime,
      card_divisors_mul_coprime hc2, card_divisors_mul_coprime hc1,
      Nat.divisors_prime_pow p2_prime, p37_prime.divisors, p13_prime.divisors]
    simp
  · refine ⟨2 ^ 2 * 3 * 3851755393646593, by decide, ?_, by decide⟩
    have hc1 : Nat.Coprime (2 ^ 2) 3 := by decide
    have hc2 : Nat.Coprime (2 ^ 2 * 3) 3851755393646593 := by decide
    rw [Nat.totient_mul hc2, Nat.totient_mul hc1,
      Nat.totient_prime_pow p2_prime (by decide), Nat.totient_prime p3_prime,
      Nat.totient_prime p15_prime,
      card_divisors_mul_coprime hc2, card_divisors_mul_coprime hc1,
      Nat.divisors_prime_pow p2_prime, p3_prime.divisors, p15_prime.divisors]
    simp
  · exact case_prime p65537_prime (by decide) (by decide)
