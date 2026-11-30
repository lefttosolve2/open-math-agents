import OMAStatements.S_oeis_a215343

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a215343

namespace OEIS_A215343_Proof

private lemma eval_cyclotomic_prime_pow_mul {q m : ℕ} (hq : q.Prime) :
    ∀ (j : ℕ) (x : ℤ),
      (Polynomial.cyclotomic (q ^ (j + 1) * m) ℤ).eval x =
        (Polynomial.cyclotomic (m * q) ℤ).eval (x ^ (q ^ j))
  | 0, x => by simp [mul_comm]
  | j + 1, x => by
    have hdiv : q ∣ q ^ (j + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) m
    have hmul : q ^ (j + 2) * m = (q ^ (j + 1) * m) * q := by ring
    rw [hmul, ← Polynomial.cyclotomic_expand_eq_cyclotomic hq hdiv, Polynomial.expand_eval,
      eval_cyclotomic_prime_pow_mul hq j (x ^ q), ← pow_mul, ← pow_succ']

private lemma cyclotomic_mul_dvd_geom_sum {m q : ℕ} (hm : 0 < m) (hq : 1 < q) :
    Polynomial.cyclotomic (m * q) ℤ ∣
      ∑ i ∈ Finset.range q, (Polynomial.X ^ m : Polynomial ℤ) ^ i := by
  have hmq_pos : 0 < m * q := Nat.mul_pos hm (by omega)
  have hsub : m.divisors ⊆ (m * q).divisors := by
    intro e he
    rw [Nat.mem_divisors] at he ⊢
    exact ⟨he.1.trans (dvd_mul_right m q), hmq_pos.ne'⟩
  have h1 : ∏ e ∈ (m * q).divisors, Polynomial.cyclotomic e ℤ = Polynomial.X ^ (m * q) - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hmq_pos ℤ
  have h2 : ∏ e ∈ m.divisors, Polynomial.cyclotomic e ℤ = Polynomial.X ^ m - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℤ
  have hgeom :
      (∑ i ∈ Finset.range q, (Polynomial.X ^ m : Polynomial ℤ) ^ i) * (Polynomial.X ^ m - 1) =
        Polynomial.X ^ (m * q) - 1 := by
    rw [geom_sum_mul, ← pow_mul]
  have hprod :
      (∏ e ∈ (m * q).divisors \ m.divisors, Polynomial.cyclotomic e ℤ) * (Polynomial.X ^ m - 1) =
        (∑ i ∈ Finset.range q, (Polynomial.X ^ m : Polynomial ℤ) ^ i) * (Polynomial.X ^ m - 1) := by
    calc
      (∏ e ∈ (m * q).divisors \ m.divisors, Polynomial.cyclotomic e ℤ) * (Polynomial.X ^ m - 1)
        = (∏ e ∈ (m * q).divisors \ m.divisors, Polynomial.cyclotomic e ℤ) *
            ∏ e ∈ m.divisors, Polynomial.cyclotomic e ℤ := by rw [h2]
      _ = ∏ e ∈ (m * q).divisors, Polynomial.cyclotomic e ℤ := Finset.prod_sdiff hsub
      _ = Polynomial.X ^ (m * q) - 1 := h1
      _ = (∑ i ∈ Finset.range q, (Polynomial.X ^ m : Polynomial ℤ) ^ i) *
            (Polynomial.X ^ m - 1) := hgeom.symm
  have hne : (Polynomial.X ^ m - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hev := congr_arg (Polynomial.eval 0) h0
    simp [zero_pow hm.ne'] at hev
  have heq :
      ∏ e ∈ (m * q).divisors \ m.divisors, Polynomial.cyclotomic e ℤ =
        ∑ i ∈ Finset.range q, (Polynomial.X ^ m : Polynomial ℤ) ^ i :=
    mul_right_cancel₀ hne hprod
  rw [← heq]
  apply Finset.dvd_prod_of_mem
  rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
  refine ⟨⟨dvd_refl _, hmq_pos.ne'⟩, ?_⟩
  rintro ⟨hd, -⟩
  have hle := Nat.le_of_dvd hm hd
  nlinarith

private lemma not_sq_dvd_geom_sum_of_dvd_sub_one {q : ℕ} {A : ℤ} (hq : q.Prime) (hodd : Odd q)
    (hA : (q : ℤ) ∣ A - 1) : ¬ (q : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range q, A ^ i := by
  obtain ⟨t, ht⟩ := hA
  have hAeq : A = 1 + (q : ℤ) * t := by linarith
  have hq2_zero : ((q : ZMod (q ^ 2)) ^ 2) = 0 := by
    norm_cast
    exact ZMod.natCast_self (q ^ 2)
  have hpow : ∀ i : ℕ, (A : ZMod (q ^ 2)) ^ i =
      1 + (i : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [_root_.pow_succ (A : ZMod (q ^ 2)) i, ih, hAeq]
      push_cast
      calc
        (1 + (i : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2))) *
            (1 + (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)))
          = 1 + ((i : ZMod (q ^ 2)) + 1) * (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) +
              (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) ^ 2 * ((q : ZMod (q ^ 2)) ^ 2) := by ring
        _ = 1 + ((i : ZMod (q ^ 2)) + 1) * (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) := by
            rw [hq2_zero, mul_zero, add_zero]
  have hsum : ((∑ i ∈ Finset.range q, A ^ i : ℤ) : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) := by
    push_cast
    simp_rw [hpow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hfactor :
        ∑ x ∈ Finset.range q, (x : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) =
          ((∑ x ∈ Finset.range q, x : ℕ) : ZMod (q ^ 2)) *
            (q : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) := by
      simp_rw [← Finset.sum_mul]
      push_cast
      rfl
    rw [hfactor, Finset.sum_range_id]
    obtain ⟨s, hs⟩ := hodd
    have hdiv2 : q * (q - 1) / 2 = q * s := by
      have hqs : q - 1 = 2 * s := by omega
      have : q * (q - 1) = 2 * (q * s) := by rw [hqs]; ring
      omega
    rw [hdiv2]
    have hzero : ((q * s : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
      calc
        ((q * s : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))
          = (s : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) ^ 2) := by push_cast; ring
        _ = 0 := by rw [hq2_zero, mul_zero]
    rw [hzero, zero_mul, add_zero]
  intro hdvd
  obtain ⟨c, hc⟩ := hdvd
  have h0 : ((∑ i ∈ Finset.range q, A ^ i : ℤ) : ZMod (q ^ 2)) = 0 := by
    rw [hc]
    push_cast
    rw [hq2_zero, zero_mul]
  rw [hsum] at h0
  have hq2_dvd_q : q ^ 2 ∣ q := (ZMod.natCast_eq_zero_iff q (q ^ 2)).mp h0
  have hle := Nat.le_of_dvd hq.pos hq2_dvd_q
  have h2 := hq.two_le
  nlinarith

private lemma linear_le_pow_sub_one {a q : ℕ} (ha : 2 ≤ a) (hq : 5 ≤ q) :
    q * (a + 1) ≤ a ^ q - 1 := by
  suffices h : q * (a + 1) + 1 ≤ a ^ q by omega
  induction q, hq using Nat.le_induction with
  | base =>
    have ha2 : 4 ≤ a ^ 2 := by nlinarith
    have ha4 : 16 ≤ a ^ 4 := by
      have : a ^ 4 = (a ^ 2) ^ 2 := by ring
      nlinarith
    have ha5 : 16 * a ≤ a ^ 5 := by
      have : a ^ 5 = a ^ 4 * a := by ring
      nlinarith
    omega
  | succ k hk ih =>
    rw [pow_succ']
    have : 2 * (k * (a + 1) + 1) ≤ a * a ^ k := by
      calc
        2 * (k * (a + 1) + 1) ≤ a * (k * (a + 1) + 1) := Nat.mul_le_mul_right _ ha
        _ ≤ a * a ^ k := Nat.mul_le_mul_left _ ih
    nlinarith

private lemma nat_bound_for_bang {q k m : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hk : 1 ≤ k)
    (hm2 : 2 ≤ m) (hd8 : 8 ≤ q ^ k * m) :
    q * (2 ^ (q ^ (k - 1)) + 1) ^ m.totient ≤ ((2 ^ (q ^ (k - 1))) ^ q - 1) ^ m.totient := by
  set a := 2 ^ (q ^ (k - 1))
  have ha2 : 2 ≤ a := by
    have h1 : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ hq.pos
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (q ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) h1
  have hstep : a + 1 ≤ a ^ q - 1 := by
    have : a ^ 3 ≤ a ^ q := Nat.pow_le_pow_right (by omega) hq3
    have : 8 ≤ a ^ 3 := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ a ^ 3 := Nat.pow_le_pow_left ha2 3
    have : a * 4 ≤ a ^ 3 := by
      have : 4 ≤ a ^ 2 := by nlinarith
      nlinarith
    omega
  have hphi1 : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
  by_cases hq5 : 5 ≤ q
  · have hlin : q * (a + 1) ≤ a ^ q - 1 := linear_le_pow_sub_one ha2 hq5
    have hpow : (a + 1) ^ (m.totient - 1) ≤ (a ^ q - 1) ^ (m.totient - 1) :=
      Nat.pow_le_pow_left hstep _
    calc
      q * (a + 1) ^ m.totient
        = q * ((a + 1) * (a + 1) ^ (m.totient - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel hphi1]
      _ = (q * (a + 1)) * (a + 1) ^ (m.totient - 1) := by ring
      _ ≤ (a ^ q - 1) * (a ^ q - 1) ^ (m.totient - 1) := Nat.mul_le_mul hlin hpow
      _ = (a ^ q - 1) ^ m.totient := by rw [← pow_succ', Nat.sub_add_cancel hphi1]
  · have hqeq3 : q = 3 := by
      have hlt : q < 5 := by omega
      interval_cases q
      · rfl
      · exfalso; exact (by norm_num : ¬ Nat.Prime 4) hq
    subst hqeq3
    by_cases hk2 : 2 ≤ k
    · have ha8 : 8 ≤ a := by
        have h3 : 3 ≤ 3 ^ (k - 1) := by
          calc
            3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc
          8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (3 ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) h3
      have hlin : 3 * (a + 1) ≤ a ^ 3 - 1 := by
        have ha2' : 64 ≤ a ^ 2 := by nlinarith
        have ha3' : a ^ 3 = a ^ 2 * a := by ring
        have : 64 * a ≤ a ^ 3 := by nlinarith
        omega
      have hpow : (a + 1) ^ (m.totient - 1) ≤ (a ^ 3 - 1) ^ (m.totient - 1) :=
        Nat.pow_le_pow_left hstep _
      calc
        3 * (a + 1) ^ m.totient
          = (3 * (a + 1)) * (a + 1) ^ (m.totient - 1) := by
              rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hphi1]
        _ ≤ (a ^ 3 - 1) * (a ^ 3 - 1) ^ (m.totient - 1) := Nat.mul_le_mul hlin hpow
        _ = (a ^ 3 - 1) ^ m.totient := by rw [← pow_succ', Nat.sub_add_cancel hphi1]
    · have hk1 : k = 1 := by omega
      subst hk1
      have haeq2 : a = 2 := by simp [a]
      rw [haeq2]
      have hm3 : 3 ≤ m := by omega
      have hphi2 : 2 ≤ m.totient := by
        obtain ⟨s, hs⟩ := Nat.totient_even (by omega : 2 < m)
        omega
      have hpow : (2 + 1) ^ (m.totient - 2) ≤ (2 ^ 3 - 1) ^ (m.totient - 2) :=
        Nat.pow_le_pow_left (by norm_num) _
      calc
        3 * (2 + 1) ^ m.totient
          = (3 * (2 + 1) ^ 2) * (2 + 1) ^ (m.totient - 2) := by
              rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hphi2]
        _ ≤ (2 ^ 3 - 1) ^ 2 * (2 ^ 3 - 1) ^ (m.totient - 2) :=
              Nat.mul_le_mul (by norm_num) hpow
        _ = (2 ^ 3 - 1) ^ m.totient := by rw [← pow_add, Nat.add_sub_cancel' hphi2]

private lemma exists_prime_orderOf_two {d : ℕ} (hd8 : 8 ≤ d) (hdeven : Even d) :
    ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = d := by
  have hd_pos : 0 < d := by omega
  set z : ℤ := (Polynomial.cyclotomic d ℤ).eval 2
  have hz_pos : 0 < z := Polynomial.cyclotomic_pos' d (show (1 : ℤ) < 2 by norm_num)
  set N : ℕ := z.natAbs
  have hNz : (N : ℤ) = z := Int.natAbs_of_nonneg hz_pos.le
  have hN_gt_one : 1 < N := by
    have := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < d) (by norm_num : (2 : ℕ) ≠ 1)
    simpa [N, z] using this
  have hN_dvd_mersenne : N ∣ 2 ^ d - 1 := by
    have hpoly : Polynomial.cyclotomic d ℤ ∣ Polynomial.X ^ d - 1 := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl d, hd_pos.ne'⟩)
    obtain ⟨g, hg⟩ := hpoly
    have hev : (2 : ℤ) ^ d - 1 = z * g.eval 2 := by
      have := congr_arg (Polynomial.eval (2 : ℤ)) hg
      simpa [z] using this
    have hdvd_int : (N : ℤ) ∣ ((2 ^ d - 1 : ℕ) : ℤ) := by
      have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hNz]
      exact ⟨g.eval 2, hev⟩
    exact Int.ofNat_dvd.mp hdvd_int
  have hN_odd : ¬ 2 ∣ N := by
    intro h2
    have h2m : 2 ∣ 2 ^ d - 1 := h2.trans hN_dvd_mersenne
    have h2p : 2 ∣ 2 ^ d := dvd_pow_self 2 hd_pos.ne'
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
    have h21 : 2 ∣ 1 := by
      have := (Nat.dvd_add_iff_right h2m).mpr (by rwa [Nat.sub_add_cancel h1le])
      exact this
    omega
  -- Helper: casting eval of cyclotomic to ZMod r
  have hcast_root : ∀ {r : ℕ}, r ∣ N → (Polynomial.cyclotomic d (ZMod r)).IsRoot (2 : ZMod r) := by
    intro r hr
    rw [Polynomial.IsRoot.def]
    have h0 : (z : ZMod r) = 0 := by
      rw [← hNz]
      exact_mod_cast (ZMod.natCast_eq_zero_iff N r).mpr hr
    have hmap : (Polynomial.cyclotomic d (ZMod r)).eval (2 : ZMod r) = (z : ZMod r) := by
      have := Polynomial.eval_intCast_map (Int.castRingHom (ZMod r)) (Polynomial.cyclotomic d ℤ) 2
      simpa [Polynomial.map_cyclotomic_int, z] using this
    rw [hmap, h0]
  -- Helper: any prime dividing both d and N satisfies the structure properties
  have hbad_props : ∀ {q : ℕ}, q.Prime → q ∣ N → q ∣ d →
      let k := padicValNat q d
      let m := d / q ^ k
      3 ≤ q ∧ 1 ≤ k ∧ d = q ^ k * m ∧ ¬ q ∣ m ∧ 2 ≤ m ∧ m < q ∧
        (q : ℤ) ∣ (2 : ℤ) ^ m - 1 := by
    intro q hq hqN hqd
    have : Fact q.Prime := ⟨hq⟩
    have hq_ne2 : q ≠ 2 := fun h => hN_odd (h ▸ hqN)
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    set k := padicValNat q d
    have hk : 1 ≤ k := one_le_padicValNat_of_dvd hd_pos.ne' hqd
    have hqk_dvd : q ^ k ∣ d := pow_padicValNat_dvd
    set m := d / q ^ k
    have hdm : d = q ^ k * m := (Nat.mul_div_cancel' hqk_dvd).symm
    have hqm : ¬ q ∣ m := by
      intro hdiv
      have : q ^ (k + 1) ∣ d := by
        rw [pow_succ, hdm]
        exact mul_dvd_mul_left (q ^ k) hdiv
      exact pow_succ_padicValNat_not_dvd hd_pos.ne' this
    have h2m : 2 ∣ m := by
      have h2d : 2 ∣ q ^ k * m := by
        rw [← hdm]
        exact even_iff_two_dvd.mp hdeven
      have hcop : Nat.Coprime 2 (q ^ k) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          intro h2q
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
          exact hq_ne2 this.symm)).pow_right k
      exact hcop.dvd_of_dvd_mul_left h2d
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
      rw [hm0, mul_zero] at hdm
      omega
    have hm2 : 2 ≤ m := Nat.le_of_dvd hm_pos h2m
    have hroot : (Polynomial.cyclotomic (q ^ k * m) (ZMod q)).IsRoot (2 : ZMod q) := by
      rw [← hdm]
      exact hcast_root hqN
    have : NeZero (m : ZMod q) := ⟨mt (ZMod.natCast_eq_zero_iff m q).mp hqm⟩
    have hprim : IsPrimitiveRoot (2 : ZMod q) m :=
      (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (m := m) (k := k) (p := q)).mp hroot
    have h2_ne0 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hq2 : q ∣ 2 := by
        have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
        exact this
      have := Nat.le_of_dvd (by norm_num) hq2
      omega
    have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
    have hm_dvd : m ∣ q - 1 := by
      rw [hprim.eq_orderOf]
      exact orderOf_dvd_of_pow_eq_one hflt
    have hm_lt : m < q := by
      have := Nat.le_of_dvd (by omega) hm_dvd
      omega
    have hq_dvd_pow : (q : ℤ) ∣ (2 : ℤ) ^ m - 1 := by
      have hpow1 : (2 : ZMod q) ^ m = 1 := hprim.pow_eq_one
      have h0 : (((2 : ℤ) ^ m - 1 : ℤ) : ZMod q) = 0 := by
        push_cast
        rw [hpow1, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    exact ⟨hq3, hk, hdm, hqm, hm2, hm_lt, hq_dvd_pow⟩
  -- Uniqueness of prime dividing both d and N
  have huniq : ∀ {q₁ q₂ : ℕ}, q₁.Prime → q₁ ∣ N → q₁ ∣ d →
      q₂.Prime → q₂ ∣ N → q₂ ∣ d → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₁N hq₁d hq₂ hq₂N hq₂d
    by_contra hne
    obtain ⟨-, -, hdm₁, -, -, hm₁_lt, -⟩ := hbad_props hq₁ hq₁N hq₁d
    obtain ⟨-, -, hdm₂, -, -, hm₂_lt, -⟩ := hbad_props hq₂ hq₂N hq₂d
    have hq₂_dvd_m₁ : q₂ ∣ d / q₁ ^ padicValNat q₁ d := by
      have hq₂d' : q₂ ∣ q₁ ^ padicValNat q₁ d * (d / q₁ ^ padicValNat q₁ d) := by rwa [← hdm₁]
      rcases hq₂.dvd_mul.mp hq₂d' with h | h
      · exfalso
        have := hq₂.dvd_of_dvd_pow h
        exact hne ((Nat.prime_dvd_prime_iff_eq hq₂ hq₁).mp this).symm
      · exact h
    have hq₁_dvd_m₂ : q₁ ∣ d / q₂ ^ padicValNat q₂ d := by
      have hq₁d' : q₁ ∣ q₂ ^ padicValNat q₂ d * (d / q₂ ^ padicValNat q₂ d) := by rwa [← hdm₂]
      rcases hq₁.dvd_mul.mp hq₁d' with h | h
      · exfalso
        have := hq₁.dvd_of_dvd_pow h
        exact hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp this)
      · exact h
    have hm₁_pos : 0 < d / q₁ ^ padicValNat q₁ d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hdm₁; omega
    have hm₂_pos : 0 < d / q₂ ^ padicValNat q₂ d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hdm₂; omega
    have h1 := Nat.le_of_dvd hm₁_pos hq₂_dvd_m₁
    have h2 := Nat.le_of_dvd hm₂_pos hq₁_dvd_m₂
    omega
  -- Show there exists a prime divisor r of N not dividing d
  have hex : ∃ r : ℕ, r.Prime ∧ r ∣ N ∧ ¬ r ∣ d := by
    by_contra hall
    push Not at hall
    set q := N.minFac
    have hq : q.Prime := Nat.minFac_prime hN_gt_one.ne'
    have hqN : q ∣ N := Nat.minFac_dvd N
    have hqd : q ∣ d := hall q hq hqN
    obtain ⟨hq3, hk, hdm, hqm, hm2, -, hq_dvd_pow⟩ := hbad_props hq hqN hqd
    set k := padicValNat q d
    set m := d / q ^ k
    set a : ℕ := 2 ^ (q ^ (k - 1))
    -- Show z = eval a (cyclotomic (m * q) ℤ)
    have hz_eval : z = (Polynomial.cyclotomic (m * q) ℤ).eval (a : ℤ) := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have := eval_cyclotomic_prime_pow_mul (m := m) hq (k - 1) 2
      rw [hk1, ← hdm] at this
      simpa [z, a] using this
    -- Step A: Show q < N
    have hq_lt_N : q < N := by
      have ha2 : 2 ≤ a := by
        have h1 : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ hq.pos
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (q ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) h1
      have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
      have haq_gt1 : (1 : ℝ) < ((a : ℝ) ^ q) := one_lt_pow₀ ha_gt1 (by omega)
      have hexp_eval :
          (Polynomial.cyclotomic m ℝ).eval ((a : ℝ) ^ q) =
            (N : ℝ) * (Polynomial.cyclotomic m ℝ).eval (a : ℝ) := by
        have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqm ℝ
        have hev := congr_arg (Polynomial.eval (a : ℝ)) hexp
        rw [Polynomial.expand_eval, Polynomial.eval_mul] at hev
        have hNR : (Polynomial.cyclotomic (m * q) ℝ).eval (a : ℝ) = (N : ℝ) := by
          have := Polynomial.eval_intCast_map (Int.castRingHom ℝ) (Polynomial.cyclotomic (m * q) ℤ) (a : ℤ)
          rw [Polynomial.map_cyclotomic_int] at this
          simp only [Int.coe_castRingHom, Int.cast_natCast] at this
          rw [this, ← hz_eval, ← hNz, Int.cast_natCast]
        rwa [hNR] at hev
      have hlow : ((a : ℝ) ^ q - 1) ^ m.totient < (Polynomial.cyclotomic m ℝ).eval ((a : ℝ) ^ q) :=
        Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hm2 haq_gt1
      have hhigh : (Polynomial.cyclotomic m ℝ).eval (a : ℝ) ≤ ((a : ℝ) + 1) ^ m.totient :=
        Polynomial.cyclotomic_eval_le_add_one_pow_totient ha_gt1 m
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hchain : ((a : ℝ) ^ q - 1) ^ m.totient < (N : ℝ) * ((a : ℝ) + 1) ^ m.totient := by
        calc
          ((a : ℝ) ^ q - 1) ^ m.totient
            < (Polynomial.cyclotomic m ℝ).eval ((a : ℝ) ^ q) := hlow
          _ = (N : ℝ) * (Polynomial.cyclotomic m ℝ).eval (a : ℝ) := hexp_eval
          _ ≤ (N : ℝ) * ((a : ℝ) + 1) ^ m.totient := mul_le_mul_of_nonneg_left hhigh hN_nonneg
      have hnat_bd : q * (a + 1) ^ m.totient ≤ (a ^ q - 1) ^ m.totient :=
        nat_bound_for_bang hq hq3 hk hm2 (hdm ▸ hd8)
      have hreal_bd : (q : ℝ) * ((a : ℝ) + 1) ^ m.totient ≤ ((a : ℝ) ^ q - 1) ^ m.totient := by
        have h1le : 1 ≤ a ^ q := Nat.one_le_pow q a (by omega)
        have hcast : ((q * (a + 1) ^ m.totient : ℕ) : ℝ) ≤ (((a ^ q - 1) ^ m.totient : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat_bd
        push_cast [Nat.cast_sub h1le] at hcast
        exact hcast
      have hstrict : (q : ℝ) * ((a : ℝ) + 1) ^ m.totient < (N : ℝ) * ((a : ℝ) + 1) ^ m.totient :=
        lt_of_le_of_lt hreal_bd hchain
      have hpos_pow : (0 : ℝ) < ((a : ℝ) + 1) ^ m.totient := by positivity
      exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right hstrict hpos_pow.le)
    -- Step B: Show ¬ q ^ 2 ∣ N
    have hnot_q2 : ¬ q ^ 2 ∣ N := by
      have hdvd_poly := cyclotomic_mul_dvd_geom_sum (by omega : 0 < m) (by omega : 1 < q)
      obtain ⟨g, hg⟩ := hdvd_poly
      have hev_dvd : (N : ℤ) ∣ ∑ i ∈ Finset.range q, ((a ^ m : ℕ) : ℤ) ^ i := by
        have hev := congr_arg (Polynomial.eval (a : ℤ)) hg
        simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_pow,
          Polynomial.eval_X] at hev
        refine ⟨g.eval (a : ℤ), ?_⟩
        rw [hNz, hz_eval]
        simpa [Nat.cast_pow] using hev
      have hA_sub : (q : ℤ) ∣ ((a ^ m : ℕ) : ℤ) - 1 := by
        have hpow_eq : ((a ^ m : ℕ) : ℤ) = ((2 : ℤ) ^ m) ^ (q ^ (k - 1)) := by
          simp only [a, Nat.cast_pow, Nat.cast_ofNat]
          rw [← pow_mul, ← pow_mul, mul_comm]
        rw [hpow_eq]
        have hdvd_sub : (2 : ℤ) ^ m - 1 ∣ ((2 : ℤ) ^ m) ^ (q ^ (k - 1)) - 1 := by
          simpa only [one_pow] using sub_dvd_pow_sub_pow ((2 : ℤ) ^ m) 1 (q ^ (k - 1))
        exact hq_dvd_pow.trans hdvd_sub
      have hodd : Odd q := hq.odd_of_ne_two (by omega)
      have hnot_sum := not_sq_dvd_geom_sum_of_dvd_sub_one hq hodd hA_sub
      intro hq2N
      apply hnot_sum
      have hq2N_int : (q : ℤ) ^ 2 ∣ (N : ℤ) := by exact_mod_cast hq2N
      exact hq2N_int.trans hev_dvd
    -- Step C: Derive q ^ 2 ∣ N from q < N and uniqueness
    obtain ⟨c, hc⟩ := hqN
    have hc_gt1 : 1 < c := by nlinarith
    set r := c.minFac
    have hr : r.Prime := Nat.minFac_prime hc_gt1.ne'
    have hrc : r ∣ c := Nat.minFac_dvd c
    have hrN : r ∣ N := by rw [hc]; exact dvd_mul_of_dvd_right hrc q
    have hrd : r ∣ d := hall r hr hrN
    have hrq : r = q := huniq hr hrN hrd hq ⟨c, hc⟩ hqd
    have hqc : q ∣ c := hrq ▸ hrc
    have hq2N : q ^ 2 ∣ N := by
      rw [hc, sq]
      exact mul_dvd_mul_left q hqc
    exact hnot_q2 hq2N
  obtain ⟨r, hr, hrN, hrd⟩ := hex
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero (d : ZMod r) := ⟨mt (ZMod.natCast_eq_zero_iff d r).mp hrd⟩
  have hroot : (Polynomial.cyclotomic d (ZMod r)).IsRoot (2 : ZMod r) := hcast_root hrN
  have hprim : IsPrimitiveRoot (2 : ZMod r) d :=
    (Polynomial.isRoot_cyclotomic_iff (n := d) (R := ZMod r)).mp hroot
  exact ⟨r, hr, hprim.eq_orderOf.symm⟩

private lemma poulet_odd_ge_nine {m : ℕ} (hm : Poulet m) : Odd m ∧ 9 ≤ m := by
  have hcop : Nat.Coprime m 2 := Nat.coprime_of_fermatPsp hm (by norm_num)
  have hodd : Odd m := by
    rw [Nat.odd_iff]
    have : ¬ 2 ∣ m := fun h => by
      have := Nat.dvd_gcd h (dvd_refl 2)
      rw [hcop.gcd_eq_one] at this
      omega
    omega
  refine ⟨hodd, ?_⟩
  by_contra hlt
  have h1 : 1 < m := hm.2.2
  have hnp : ¬ m.Prime := hm.2.1
  have hlt9 : m < 9 := by omega
  interval_cases m
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · obtain ⟨k, hk⟩ := hodd; omega
  · exact hnp (by norm_num)
  · obtain ⟨k, hk⟩ := hodd; omega
  · exact hnp (by norm_num)
  · obtain ⟨k, hk⟩ := hodd; omega

private lemma poulet_341 : Poulet 341 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Nat.probablePrime_iff_modEq 341 (by norm_num)]
    have h10 : 2 ^ 10 ≡ 1 [MOD 341] := by decide
    have h340 : (2 ^ 10) ^ 34 ≡ 1 ^ 34 [MOD 341] := h10.pow 34
    rw [one_pow] at h340
    rw [show 341 - 1 = 10 * 34 by norm_num, pow_mul]
    exact h340
  · have : 341 = 11 * 31 := by norm_num
    rw [this]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)

private lemma poulet_step {p m : ℕ} (hp : Poulet p) (hm : Poulet m) (hpm : p ∣ m)
    (hdiv : p - 1 ∣ m / p - 1) :
    ∃ m' : ℕ, m < m' ∧ Poulet m' ∧ p ∣ m' ∧ p - 1 ∣ m' / p - 1 ∧
      ∃ n : ℕ, 1 ≤ n ∧ m' = (n + 1) * p ^ 2 - n * p := by
  obtain ⟨hodd_m, hm9⟩ := poulet_odd_ge_nine hm
  obtain ⟨-, hp9⟩ := poulet_odd_ge_nine hp
  have hd8 : 8 ≤ m - 1 := by omega
  have hdeven : Even (m - 1) := by
    obtain ⟨k, hk⟩ := hodd_m
    exact ⟨k, by omega⟩
  obtain ⟨r, hr, hord⟩ := exists_prime_orderOf_two hd8 hdeven
  have : Fact r.Prime := ⟨hr⟩
  have hr_ne2 : r ≠ 2 := by
    intro h2
    subst h2
    have h0 : (2 : ZMod 2) = 0 := rfl
    rw [h0, orderOf_zero] at hord
    omega
  have h2_ne0 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hr2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have := Nat.le_of_dvd (by norm_num) hr2
    have := hr.two_le
    omega
  have hflt : (2 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hd_dvd_r : m - 1 ∣ r - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have hm_lt_r : m < r := by
    have hle : m - 1 ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hd_dvd_r
    have hne : m ≠ r := fun h => hm.2.1 (h ▸ hr)
    omega
  have hcop_mr : Nat.Coprime m r := by
    rw [Nat.coprime_comm, hr.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hm_lt_r
  have hmr_sub : m * r - 1 = m * (r - 1) + (m - 1) := by
    have hr1 : 1 ≤ r := hr.pos
    have hm1 : 1 ≤ m := by omega
    have hmr1 : 1 ≤ m * r := by nlinarith
    zify [hm1, hr1, hmr1]
    ring
  have hd_dvd_mr : m - 1 ∣ m * r - 1 := by
    rw [hmr_sub]
    exact dvd_add (dvd_mul_of_dvd_right hd_dvd_r m) (dvd_refl _)
  have hpow_dvd : 2 ^ (m - 1) - 1 ∣ 2 ^ (m * r - 1) - 1 := by
    obtain ⟨c, hc⟩ := hd_dvd_mr
    simpa only [one_pow, pow_mul, hc] using Nat.sub_dvd_pow_sub_pow (2 ^ (m - 1)) 1 c
  have hr_dvd_pow : r ∣ 2 ^ (m - 1) - 1 := by
    have h1 : (2 : ZMod r) ^ (m - 1) = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one (2 : ZMod r)
    have h0 : (((2 ^ (m - 1) - 1 : ℕ) : ZMod r)) = 0 := by
      have h1le : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h1, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ r).mp h0
  have hmr_poulet : Poulet (m * r) := by
    refine ⟨?_, ?_, ?_⟩
    · exact hcop_mr.mul_dvd_of_dvd_of_dvd (hm.1.trans hpow_dvd) (hr_dvd_pow.trans hpow_dvd)
    · exact Nat.not_prime_mul (by omega) hr.ne_one
    · nlinarith [hr.two_le]
  have hpmr : p ∣ m * r := dvd_mul_of_dvd_left hpm r
  have hq_pos : 1 ≤ m / p := by
    have := Nat.le_of_dvd (by omega) hpm
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv_eq : m * r / p = (m / p) * r := (Nat.div_mul_right_comm hpm r).symm
  have hp_sub_dvd_m_sub : p - 1 ∣ m - 1 := by
    have hm_eq : m - 1 = p * (m / p - 1) + (p - 1) := by
      have hmul := Nat.mul_div_cancel' hpm
      zify [hq_pos, (by omega : 1 ≤ p), (by omega : 1 ≤ m)] at hmul ⊢
      linarith
    rw [hm_eq]
    exact dvd_add (dvd_mul_of_dvd_right hdiv p) (dvd_refl _)
  have hp_sub_dvd_r_sub : p - 1 ∣ r - 1 := hp_sub_dvd_m_sub.trans hd_dvd_r
  have hdiv_new : p - 1 ∣ m * r / p - 1 := by
    rw [hdiv_eq]
    have hsub : (m / p) * r - 1 = (m / p) * (r - 1) + (m / p - 1) := by
      have hr1 : 1 ≤ r := hr.pos
      have hqr1 : 1 ≤ (m / p) * r := by nlinarith
      zify [hq_pos, hr1, hqr1]
      ring
    rw [hsub]
    exact dvd_add (dvd_mul_of_dvd_right hp_sub_dvd_r_sub (m / p)) hdiv
  have hp_lt_q : p < m * r / p := by
    rw [hdiv_eq]
    have hpm_le : p ≤ m := Nat.le_of_dvd (by omega) hpm
    nlinarith
  obtain ⟨c, hc⟩ := hdiv_new
  have hc2 : 2 ≤ c := by
    have : p - 1 < m * r / p - 1 := by omega
    nlinarith
  refine ⟨m * r, by nlinarith [hr.two_le], hmr_poulet, hpmr, ⟨c, hc⟩, c - 1, by omega, ?_⟩
  have hq_eq : m * r / p = (c - 1) * (p - 1) + p := by
    have h1 : 1 ≤ m * r / p := by omega
    zify [h1, (by omega : 1 ≤ p), (by omega : 1 ≤ c)] at hc ⊢
    nlinarith
  have hmr_eq : m * r = p * ((c - 1) * (p - 1) + p) := by
    rw [← hq_eq]
    exact (Nat.mul_div_cancel' hpmr).symm
  have hge : (c - 1) * p ≤ (c - 1 + 1) * p ^ 2 := by
    have : p ≤ p ^ 2 := by nlinarith
    nlinarith
  zify [hge, (by omega : 1 ≤ p)] at hmr_eq ⊢
  rw [hmr_eq]
  ring

private lemma poulet_infinite_for_p (p : ℕ) (hp : Poulet p) :
    Set.Infinite {m : ℕ | Poulet m ∧ ∃ n : ℕ, 1 ≤ n ∧ m = (n + 1) * p ^ 2 - n * p} := by
  let S := {m : ℕ // Poulet m ∧ p ∣ m ∧ p - 1 ∣ m / p - 1}
  let next : S → S := fun x =>
    let h := poulet_step hp x.2.1 x.2.2.1 x.2.2.2
    ⟨Classical.choose h,
      (Classical.choose_spec h).2.1,
      (Classical.choose_spec h).2.2.1,
      (Classical.choose_spec h).2.2.2.1⟩
  have hnext_gt : ∀ x : S, x.val < (next x).val := fun x =>
    (Classical.choose_spec (poulet_step hp x.2.1 x.2.2.1 x.2.2.2)).1
  have hnext_mem : ∀ x : S,
      (next x).val ∈ {m : ℕ | Poulet m ∧ ∃ n : ℕ, 1 ≤ n ∧ m = (n + 1) * p ^ 2 - n * p} :=
    fun x =>
      let h := Classical.choose_spec (poulet_step hp x.2.1 x.2.2.1 x.2.2.2)
      ⟨h.2.1, h.2.2.2.2⟩
  let x0 : S := ⟨p, hp, dvd_refl p, by
    rw [Nat.div_self (by have := hp.2.2; omega), Nat.sub_self]
    exact dvd_zero _⟩
  let seq : ℕ → S := fun k => Nat.rec x0 (fun _ acc => next acc) k
  let f : ℕ → ℕ := fun k => (seq (k + 1)).val
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun k => hnext_gt (seq (k + 1))
  exact Set.infinite_of_injective_forall_mem hf_strict.injective fun k => hnext_mem (seq k)

end OEIS_A215343_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a215343.main := by
  refine ⟨?_, OEIS_A215343_Proof.poulet_infinite_for_p⟩
  refine (OEIS_A215343_Proof.poulet_infinite_for_p 341 OEIS_A215343_Proof.poulet_341).mono ?_
  rintro m ⟨hm, n, hn, rfl⟩
  exact ⟨hm, n, 341, hn, OEIS_A215343_Proof.poulet_341, rfl⟩
