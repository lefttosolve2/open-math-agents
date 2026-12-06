import OMAStatements.S_mo_217526

open Filter Topology Finset

namespace OMA.S_mo_217526_Proof

private noncomputable def f (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) / 3)

private noncomputable def g (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) / 3 - 1)

private noncomputable def muSign (d : ℕ) : ℝ :=
  (-1 : ℝ) ^ d.primeFactors.card

private def D (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ Nat.Coprime d 6)

private lemma prime_ge_five_of_mem_primeFactors {d p : ℕ} (hcop : Nat.Coprime d 6)
    (hp : p ∈ d.primeFactors) : 5 ≤ p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    intro h
    subst h
    have : 2 ∣ Nat.gcd d 6 := Nat.dvd_gcd hp_dvd (by norm_num)
    rw [hcop.gcd_eq_one] at this
    omega
  have h3 : p ≠ 3 := by
    intro h
    subst h
    have : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd hp_dvd (by norm_num)
    rw [hcop.gcd_eq_one] at this
    omega
  have h4 : p ≠ 4 := by
    intro h
    subst h
    exact absurd hp_prime (by decide)
  have hge2 := hp_prime.two_le
  omega

private lemma f_pos {d : ℕ} (hcop : Nat.Coprime d 6) : 0 < f d := by
  unfold f
  apply Finset.prod_pos
  intro p hp
  have h5 := prime_ge_five_of_mem_primeFactors hcop hp
  have : (5 : ℝ) ≤ p := by exact_mod_cast h5
  linarith

private lemma g_pos {d : ℕ} (hcop : Nat.Coprime d 6) : 0 < g d := by
  unfold g
  apply Finset.prod_pos
  intro p hp
  have h5 := prime_ge_five_of_mem_primeFactors hcop hp
  have : (5 : ℝ) ≤ p := by exact_mod_cast h5
  linarith

private lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_p : a.Prime := hs a (Finset.mem_cons_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_cons_of_mem hp)
    have hprod_ne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_p p hp).ne_zero)
    rw [Finset.prod_cons, Nat.primeFactors_mul ha_p.ne_zero hprod_ne, ha_p.primeFactors, ih hs_p]
    ext x
    simp

private lemma prod_primeFactors_eq_self {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have h := Nat.factorization_prod_pow_eq_self hd0
  rw [Finsupp.prod] at h
  rw [Nat.support_factorization] at h
  conv_rhs => rw [← h]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : d.factorization p ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have h2 : p ^ 2 ∣ d := (hp_prime.pow_dvd_iff_le_factorization hd0).mpr hgt
    have hunit : IsUnit p := hd p (by simpa [sq] using h2)
    exact hp_prime.ne_one (Nat.isUnit_iff.mp hunit)
  have hpos : 0 < d.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hd0 (Nat.dvd_of_mem_primeFactors hp)
  have heq : d.factorization p = 1 := by omega
  rw [heq, pow_one]

private lemma sum_divisors_prod_primeFactors {d : ℕ} (hd : Squarefree d) (h : ℕ → ℝ) :
    ∑ r ∈ d.divisors, ∏ p ∈ r.primeFactors, h p = ∏ p ∈ d.primeFactors, (1 + h p) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Nat.mem_divisors]
    refine ⟨?_, hd.ne_zero⟩
    conv_rhs => rw [← prod_primeFactors_eq_self hd]
    exact Finset.prod_dvd_prod_of_subset s d.primeFactors id hs
  · intro s1 hs1 s2 hs2 heq
    rw [Finset.mem_powerset] at hs1 hs2
    have h1 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hs1 hp))
    have h2 := primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hs2 hp))
    rw [← h1, ← h2, heq]
  · intro r hr
    rw [Nat.mem_divisors] at hr
    refine ⟨r.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono hr.1 hd.ne_zero
    · exact prod_primeFactors_eq_self (hd.squarefree_of_dvd hr.1)
  · intro s hs
    rw [Finset.mem_powerset] at hs
    rw [primeFactors_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))]

private lemma sum_divisors_g {d : ℕ} (hd : Squarefree d) :
    ∑ r ∈ d.divisors, g r = f d := by
  unfold g f
  rw [sum_divisors_prod_primeFactors hd]
  apply Finset.prod_congr rfl
  intro p _
  ring

private lemma sum_divisors_muSign {d : ℕ} (hd : Squarefree d) :
    ∑ r ∈ d.divisors, muSign r = if d = 1 then 1 else 0 := by
  have h1 : ∀ r, muSign r = ∏ _p ∈ r.primeFactors, (-1 : ℝ) := by
    intro r
    simp [muSign]
  simp_rw [h1]
  rw [sum_divisors_prod_primeFactors hd]
  split_ifs with hd1
  · subst hd1
    simp
  · have hne : d.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := prod_primeFactors_eq_self hd
      rw [hemp, Finset.prod_empty] at this
      exact hd1 this.symm
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp (by norm_num)

private lemma sum_divisors_inv_g {d : ℕ} (hd : Squarefree d) (hcop : Nat.Coprime d 6) :
    ∑ r ∈ d.divisors, (1 / g r) = f d / g d := by
  have h1 : ∀ r, 1 / g r = ∏ p ∈ r.primeFactors, (1 / ((p : ℝ) / 3 - 1)) := by
    intro r
    unfold g
    rw [one_div, ← Finset.prod_inv_distrib]
    simp only [one_div]
  simp_rw [h1]
  rw [sum_divisors_prod_primeFactors hd]
  unfold f g
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h5 := prime_ge_five_of_mem_primeFactors hcop hp
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hne1 : (p : ℝ) / 3 - 1 ≠ 0 := by linarith
  have hne2 : (p : ℝ) - 3 ≠ 0 := by linarith
  field_simp
  ring

private lemma f_eq_div_pow {d : ℕ} (hd : Squarefree d) :
    f d = (d : ℝ) / (3 : ℝ) ^ d.primeFactors.card := by
  unfold f
  rw [Finset.prod_div_distrib, Finset.prod_const]
  congr 1
  have h := prod_primeFactors_eq_self hd
  conv_rhs => rw [← h, Nat.cast_prod]

private lemma three_pow_primeFactors_le {d : ℕ} (hd : Squarefree d) (hcop : Nat.Coprime d 6) :
    3 ^ d.primeFactors.card ≤ d := by
  conv_rhs => rw [← prod_primeFactors_eq_self hd]
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have := prime_ge_five_of_mem_primeFactors hcop hp
  omega

private lemma f_lcm_mul_f_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    f (Nat.lcm a b) * f (Nat.gcd a b) = f a * f b := by
  unfold f
  have h1 : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, Nat.lcm_eq_zero_iff, ha, hb,
      or_self, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      have := hp.dvd_mul.mp (dvd_trans hdvd (Nat.lcm_dvd_mul a b))
      rcases this with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩
  have h2 : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, Nat.gcd_eq_zero_iff, ha, hb,
      and_self, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
    tauto
  rw [h1, h2]
  exact Finset.prod_union_inter

private lemma g_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    g (a * b) = g a * g b := by
  unfold g
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
  rw [hab.gcd_eq_one] at hdvd
  exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hdvd

private lemma muSign_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    muSign (a * b) = muSign a * muSign b := by
  unfold muSign
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint, pow_add]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
  rw [hab.gcd_eq_one] at hdvd
  exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hdvd

private lemma mem_D_of_dvd {z d r : ℕ} (hd : d ∈ D z) (hr : r ∣ d) : r ∈ D z := by
  simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
  have hr0 : r ≠ 0 := fun h => by subst h; exact hd.2.1.ne_zero (zero_dvd_iff.mp hr)
  refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hr0, le_trans (Nat.le_of_dvd (by omega) hr) hd.1.2⟩,
    hd.2.1.squarefree_of_dvd hr, hd.2.2.coprime_dvd_left hr⟩

private lemma one_mem_D {z : ℕ} (hz : 1 ≤ z) : 1 ∈ D z := by
  simp [D, hz, squarefree_one]

private lemma card_roots_prime {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : a = 2 ∨ a = 4) :
    ((Finset.range p).filter (fun r => p ∣ r * (r + a) * (r + 6))).card = 3 := by
  have hr_eq : (Finset.range p).filter (fun r => p ∣ r * (r + a) * (r + 6)) =
      {0, p - a, p - (6 % p)} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hdvd⟩
      rcases hp.dvd_mul.mp hdvd with h12 | h3
      · rcases hp.dvd_mul.mp h12 with h1 | h2
        · left
          exact Nat.eq_zero_of_dvd_of_lt h1 hr
        · right; left
          have hlt : r + a < 2 * p := by omega
          have hpos : 0 < r + a := by omega
          obtain ⟨k, hk⟩ := h2
          have hk1 : k = 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt0 | hgt1
            · have : k = 0 := by omega
              subst this; omega
            · have : 2 * p ≤ p * k := by nlinarith
              omega
          subst hk1
          omega
      · right; right
        by_cases hp5eq : p = 5
        · subst hp5eq
          have : 6 % 5 = 1 := by norm_num
          rw [this]
          have : r + 6 = 10 := by
            obtain ⟨k, hk⟩ := h3
            have : k = 2 := by omega
            omega
          omega
        · have hp7 : 7 ≤ p := by
            by_contra hlt7
            have : p = 6 := by omega
            subst this
            exact absurd hp (by decide)
          have hmod : 6 % p = 6 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          obtain ⟨k, hk⟩ := h3
          have hk1 : k = 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt0 | hgt1
            · have : k = 0 := by omega
              subst this; omega
            · have : 2 * p ≤ p * k := by nlinarith
              omega
          subst hk1
          omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · refine ⟨by omega, ?_⟩
        have : p - a + a = p := by omega
        rw [this]
        exact dvd_mul_of_dvd_left (dvd_mul_left p _) _
      · by_cases hp5eq : p = 5
        · subst hp5eq
          refine ⟨by norm_num, ?_⟩
          exact dvd_mul_of_dvd_right (by norm_num) _
        · have hp7 : 7 ≤ p := by
            by_contra hlt7
            have : p = 6 := by omega
            subst this
            exact absurd hp (by decide)
          have hmod : 6 % p = 6 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          refine ⟨by omega, ?_⟩
          have : p - 6 + 6 = p := by omega
          rw [this]
          exact dvd_mul_left p _
  rw [hr_eq]
  have h1 : (0 : ℕ) ≠ p - a := by omega
  have h2 : (0 : ℕ) ≠ p - (6 % p) := by
    by_cases hp5eq : p = 5
    · subst hp5eq; norm_num
    · have hp7 : 7 ≤ p := by
        by_contra hlt7
        have : p = 6 := by omega
        subst this
        exact absurd hp (by decide)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have h3 : p - a ≠ p - (6 % p) := by
    by_cases hp5eq : p = 5
    · subst hp5eq
      rcases ha with rfl | rfl <;> norm_num
    · have hp7 : 7 ≤ p := by
        by_contra hlt7
        have : p = 6 := by omega
        subst this
        exact absurd hp (by decide)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using h3
  · simp [h1, h2]

private lemma card_roots_squarefree {m a : ℕ} (hm : Squarefree m) (hcop : Nat.Coprime m 6)
    (ha : a = 2 ∨ a = 4) :
    ((Finset.range m).filter (fun r => m ∣ r * (r + a) * (r + 6))).card = 3 ^ m.primeFactors.card := by
  induction hn : m.primeFactors.card generalizing m with
  | zero =>
    have hm1 : m = 1 := by
      have hemp : m.primeFactors = ∅ := Finset.card_eq_zero.mp hn
      have := prod_primeFactors_eq_self hm
      rw [hemp, Finset.prod_empty] at this
      exact this.symm
    subst hm1
    simp
  | succ k ih =>
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp5 : 5 ≤ p := prime_ge_five_of_mem_primeFactors hcop hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    set q := m / p with hq_def
    have hmq : m = p * q := (Nat.mul_div_cancel' hp_dvd).symm
    have hq_sq : Squarefree q := hm.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hmq⟩
    have hq_cop : Nat.Coprime q 6 := hcop.coprime_dvd_left ⟨p, by rw [mul_comm]; exact hmq⟩
    have hpq_cop : Nat.Coprime p q := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      have hsq : p * p ∣ m := by
        rw [hmq]
        exact Nat.mul_dvd_mul_left p hdvd
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (hm p hsq))
    have hq_card : q.primeFactors.card = k := by
      have hpf : m.primeFactors = insert p q.primeFactors := by
        rw [hmq, Nat.primeFactors_mul hp_prime.ne_zero hq_sq.ne_zero, hp_prime.primeFactors]
        ext x; simp
      have hp_not : p ∉ q.primeFactors := by
        intro hmem
        exact hp_prime.not_dvd_one (hpq_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
      rw [hpf, Finset.card_insert_of_notMem hp_not] at hn
      omega
    have ihq := ih hq_sq hq_cop hq_card
    have ihp := card_roots_prime hp_prime hp5 ha
    rw [pow_succ', ← ihq, ← ihp, ← Finset.card_product]
    apply Finset.card_bij (fun r _ => (r % p, r % q))
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt r hp_prime.pos, ?_⟩, ⟨Nat.mod_lt r (Nat.pos_of_ne_zero hq_sq.ne_zero), ?_⟩⟩
      · have hmod : r % p ≡ r [MOD p] := Nat.mod_modEq r p
        have hmul : (r % p) * (r % p + a) * (r % p + 6) ≡ r * (r + a) * (r + 6) [MOD p] :=
          ((hmod.mul (hmod.add_right a)).mul (hmod.add_right 6))
        exact (Nat.ModEq.dvd_iff hmul dvd_rfl).mpr (dvd_trans hp_dvd hr.2)
      · have hmod : r % q ≡ r [MOD q] := Nat.mod_modEq r q
        have hmul : (r % q) * (r % q + a) * (r % q + 6) ≡ r * (r + a) * (r + 6) [MOD q] :=
          ((hmod.mul (hmod.add_right a)).mul (hmod.add_right 6))
        exact (Nat.ModEq.dvd_iff hmul dvd_rfl).mpr (dvd_trans ⟨p, by rw [mul_comm]; exact hmq⟩ hr.2)
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
      have h1 : r1 % p = r2 % p := congr_arg Prod.fst heq
      have h2 : r1 % q = r2 % q := congr_arg Prod.snd heq
      have hmod : r1 ≡ r2 [MOD p * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hpq_cop).mp ⟨h1, h2⟩
      rw [← hmq] at hmod
      rw [← Nat.mod_eq_of_lt hr1.1, ← Nat.mod_eq_of_lt hr2.1]
      exact hmod
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
      let cr := Nat.chineseRemainder hpq_cop x.1 x.2
      refine ⟨cr.val % m, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hm.ne_zero), ?_⟩
        suffices hdiv : p * q ∣ cr.val % m * (cr.val % m + a) * (cr.val % m + 6) by
          rwa [← hmq] at hdiv
        apply hpq_cop.mul_dvd_of_dvd_of_dvd
        · have hmod : cr.val % m ≡ x.1 [MOD p] := by
            have h1 : cr.val % m ≡ cr.val [MOD p] := by
              have : cr.val % m ≡ cr.val [MOD m] := Nat.mod_modEq _ _
              exact this.of_dvd hp_dvd
            exact h1.trans cr.2.1
          have hmul : (cr.val % m) * (cr.val % m + a) * (cr.val % m + 6) ≡ x.1 * (x.1 + a) * (x.1 + 6) [MOD p] :=
            ((hmod.mul (hmod.add_right a)).mul (hmod.add_right 6))
          exact (Nat.ModEq.dvd_iff hmul dvd_rfl).mpr hx.1.2
        · have hmod : cr.val % m ≡ x.2 [MOD q] := by
            have h1 : cr.val % m ≡ cr.val [MOD q] := by
              have : cr.val % m ≡ cr.val [MOD m] := Nat.mod_modEq _ _
              exact this.of_dvd ⟨p, by rw [mul_comm]; exact hmq⟩
            exact h1.trans cr.2.2
          have hmul : (cr.val % m) * (cr.val % m + a) * (cr.val % m + 6) ≡ x.2 * (x.2 + a) * (x.2 + 6) [MOD q] :=
            ((hmod.mul (hmod.add_right a)).mul (hmod.add_right 6))
          exact (Nat.ModEq.dvd_iff hmul dvd_rfl).mpr hx.2.2
      · ext
        · dsimp
          have h1 : cr.val % m ≡ x.1 [MOD p] :=
            ((Nat.mod_modEq cr.val m).of_dvd hp_dvd).trans cr.2.1
          exact Eq.trans h1 (Nat.mod_eq_of_lt hx.1.1)
        · dsimp
          have h2 : cr.val % m ≡ x.2 [MOD q] :=
            ((Nat.mod_modEq cr.val m).of_dvd ⟨p, by rw [mul_comm]; exact hmq⟩).trans cr.2.2
          exact Eq.trans h2 (Nat.mod_eq_of_lt hx.2.1)

private lemma card_mod_range_mul (X m q r : ℕ) (hm : 0 < m) (hr : r < m) :
    ((Finset.range (q * m)).filter (fun t => (X + t) % m = r)).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.range ((q + 1) * m) = Finset.range (q * m) ∪ Finset.Ico (q * m) (q * m + m) := by
      ext t
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      ring_nf
      omega
    have hdisj : Disjoint (Finset.range (q * m)) (Finset.Ico (q * m) (q * m + m)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
    suffices h1 : ((Finset.Ico (q * m) (q * m + m)).filter (fun t => (X + t) % m = r)).card = 1 by omega
    let s := (r + m - X % m) % m
    have hs : s < m := Nat.mod_lt _ hm
    have hmem : q * m + s ∈ (Finset.Ico (q * m) (q * m + m)).filter (fun t => (X + t) % m = r) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hlt : X % m < m := Nat.mod_lt X hm
      have hadd : X % m + (r + m - X % m) = r + m := by omega
      calc (X + (q * m + s)) % m
          = ((X + s) + q * m) % m := by congr 1; omega
        _ = (X + s) % m := Nat.add_mul_mod_self_right _ _ _
        _ = (X % m + (r + m - X % m) % m) % m := by
            rw [Nat.add_mod]; dsimp [s]; rw [Nat.mod_mod]
        _ = (X % m + (r + m - X % m)) % m := by
            symm; rw [Nat.add_mod, Nat.mod_mod]
        _ = (r + m) % m := by rw [hadd]
        _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    rw [Finset.card_eq_one]
    refine ⟨q * m + s, ?_⟩
    ext t
    simp only [Finset.mem_singleton]
    constructor
    · intro ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht
      have hsub : t - q * m < m := by omega
      have hmod1 : (X + t) % m = (X + (q * m + s)) % m := by
        rw [ht.2]
        exact ((Finset.mem_filter.mp hmem).2).symm
      have hmod2 : t ≡ q * m + s [MOD m] := by
        have : X + t ≡ X + (q * m + s) [MOD m] := hmod1
        exact Nat.ModEq.add_left_cancel' X this
      have hmod3 : (t - q * m) % m = s % m := by
        have : q * m + (t - q * m) ≡ q * m + s [MOD m] := by
          have : q * m + (t - q * m) = t := by omega
          rw [this]; exact hmod2
        exact Nat.ModEq.add_left_cancel' (q * m) this
      rw [Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt hs] at hmod3
      omega
    · rintro rfl
      exact hmem

private lemma card_mod_Icc_approx (X m r : ℕ) (hm : 0 < m) (hr : r < m) :
    |(((Finset.Icc X (2 * X)).filter (fun n => n % m = r)).card : ℝ) - (X + 1 : ℝ) / (m : ℝ)| ≤ 1 := by
  have hbij : ((Finset.Icc X (2 * X)).filter (fun n => n % m = r)).card =
      ((Finset.range (X + 1)).filter (fun t => (X + t) % m = r)).card := by
    apply Finset.card_bij (fun n _ => n - X)
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      refine ⟨by omega, ?_⟩
      have : X + (n - X) = n := by omega
      rw [this]; exact hn.2
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨X + t, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ht.2⟩
  rw [hbij]
  set q := (X + 1) / m
  have hle1 : q * m ≤ X + 1 := Nat.div_mul_le_self (X + 1) m
  have hle2 : X + 1 ≤ (q + 1) * m := by
    have hlt : X + 1 < q * m + m := Nat.lt_div_mul_add hm (a := X + 1)
    nlinarith
  have hc_ge : q ≤ ((Finset.range (X + 1)).filter (fun t => (X + t) % m = r)).card := by
    rw [← card_mod_range_mul X m q r hm hr]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle1))
  have hc_le : ((Finset.range (X + 1)).filter (fun t => (X + t) % m = r)).card ≤ q + 1 := by
    rw [← card_mod_range_mul X m (q + 1) r hm hr]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle2))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hq1 : (q : ℝ) ≤ (X + 1 : ℝ) / m := by
    rw [le_div_iff₀ hmR]
    exact_mod_cast hle1
  have hq2 : (X + 1 : ℝ) / m ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hmR]
    have : (X + 1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * m := by exact_mod_cast hle2
    push_cast at this
    linarith
  have hc1 : (q : ℝ) ≤ (((Finset.range (X + 1)).filter (fun t => (X + t) % m = r)).card : ℝ) := by
    exact_mod_cast hc_ge
  have hc2 : (((Finset.range (X + 1)).filter (fun t => (X + t) % m = r)).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hc_le
  rw [abs_le]
  constructor <;> linarith

private lemma count_mult_approx (X m a : ℕ) (hm : Squarefree m) (hcop : Nat.Coprime m 6)
    (ha : a = 2 ∨ a = 4) :
    |(((Finset.Icc X (2 * X)).filter (fun n => m ∣ n * (n + a) * (n + 6))).card : ℝ) -
      (X + 1 : ℝ) / f m| ≤ (m : ℝ) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  let R := (Finset.range m).filter (fun r => m ∣ r * (r + a) * (r + 6))
  have hcardR : R.card = 3 ^ m.primeFactors.card := card_roots_squarefree hm hcop ha
  have hdecomp : ((Finset.Icc X (2 * X)).filter (fun n => m ∣ n * (n + a) * (n + 6))).card =
      ∑ r ∈ R, ((Finset.Icc X (2 * X)).filter (fun n => n % m = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_range]
      constructor
      · rintro ⟨hn, hdvd⟩
        refine ⟨n % m, ⟨Nat.mod_lt n hm_pos, ?_⟩, hn, rfl⟩
        have hmod : n % m ≡ n [MOD m] := Nat.mod_modEq n m
        have hmul : (n % m) * (n % m + a) * (n % m + 6) ≡ n * (n + a) * (n + 6) [MOD m] :=
          ((hmod.mul (hmod.add_right a)).mul (hmod.add_right 6))
        exact (Nat.ModEq.dvd_iff hmul dvd_rfl).mpr hdvd
      · rintro ⟨r, ⟨_, hr⟩, hn, hnr⟩
        refine ⟨hn, ?_⟩
        have hmod : n ≡ r [MOD m] := by rw [← hnr]; exact (Nat.mod_modEq n m).symm
        have hmul : n * (n + a) * (n + 6) ≡ r * (r + a) * (r + 6) [MOD m] :=
          ((hmod.mul (hmod.add_right a)).mul (hmod.add_right 6))
        exact (Nat.ModEq.dvd_iff hmul dvd_rfl).mpr hr
    · intro r1 _ r2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter] at hn1 hn2
      exact hne (hn1.2.symm.trans hn2.2)
  have hcardR' : (R.card : ℝ) = (3 : ℝ) ^ m.primeFactors.card := by exact_mod_cast hcardR
  rw [hdecomp, Nat.cast_sum, f_eq_div_pow hm, div_div_eq_mul_div, ← hcardR']
  have hsum_const : (X + 1 : ℝ) * (R.card : ℝ) / (m : ℝ) = ∑ _r ∈ R, (X + 1 : ℝ) / (m : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_const, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R, ((((Finset.Icc X (2 * X)).filter (fun n => n % m = r)).card : ℝ) - (X + 1 : ℝ) / m)|
      ≤ ∑ r ∈ R, |(((Finset.Icc X (2 * X)).filter (fun n => n % m = r)).card : ℝ) - (X + 1 : ℝ) / m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        exact card_mod_Icc_approx X m r hm_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (R.card : ℝ) := by simp
    _ ≤ (m : ℝ) := by
        rw [hcardR]
        exact_mod_cast three_pow_primeFactors_le hm hcop

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpp_mul : p * p ∣ Nat.lcm a b := hpp
  have hna : ¬ p * p ∣ a := fun h => hp.ne_one (Nat.isUnit_iff.mp (ha p h))
  have hnb : ¬ p * p ∣ b := fun h => hp.ne_one (Nat.isUnit_iff.mp (hb p h))
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · have ha' : ¬ p ∣ a / p := by
        intro h
        apply hna
        rw [← Nat.mul_div_cancel' hpa]
        exact Nat.mul_dvd_mul_left p h
      have hb' : ¬ p ∣ b / p := by
        intro h
        apply hnb
        rw [← Nat.mul_div_cancel' hpb]
        exact Nat.mul_dvd_mul_left p h
      have hlcm_dvd : Nat.lcm a b ∣ p * ((a / p) * (b / p)) := by
        apply Nat.lcm_dvd
        · rw [← mul_assoc, Nat.mul_div_cancel' hpa]
          exact dvd_mul_right a (b / p)
        · rw [mul_left_comm, Nat.mul_div_cancel' hpb]
          exact dvd_mul_left b (a / p)
      have hpp2 : p * p ∣ p * ((a / p) * (b / p)) := dvd_trans hpp_mul hlcm_dvd
      have hp_dvd_prod : p ∣ (a / p) * (b / p) := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp2
      rcases hp.dvd_mul.mp hp_dvd_prod with h | h
      · exact ha' h
      · exact hb' h
    · have hcop : Nat.Coprime (p * p) b :=
        (hp.coprime_iff_not_dvd.mpr hpb).mul_left (hp.coprime_iff_not_dvd.mpr hpb)
      exact hna (hcop.dvd_of_dvd_mul_right (dvd_trans hpp_mul (Nat.lcm_dvd_mul a b)))
  · have hcop : Nat.Coprime (p * p) a :=
      (hp.coprime_iff_not_dvd.mpr hpa).mul_left (hp.coprime_iff_not_dvd.mpr hpa)
    exact hnb (hcop.dvd_of_dvd_mul_left (dvd_trans hpp_mul (Nat.lcm_dvd_mul a b)))

private lemma selberg_upper_bound (X z a : ℕ) (hz : 1 ≤ z) (hzX : z < X) (ha : a = 2 ∨ a = 4) :
    (((Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + a).Prime ∧ (n + 6).Prime)).card : ℝ) ≤
      (X + 1 : ℝ) / (∑ r ∈ D z, 1 / g r) + (z : ℝ) ^ 4 := by
  let S : ℝ := ∑ r ∈ D z, 1 / g r
  have hS_pos : 0 < S := by
    apply Finset.sum_pos
    · intro r hr
      exact one_div_pos.mpr (g_pos (Finset.mem_filter.mp hr).2.2)
    · exact ⟨1, one_mem_D hz⟩
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  let lam : ℕ → ℝ := fun d =>
    (muSign d * f d / S) * ∑ m ∈ (D z).filter (d ∣ ·), 1 / g m
  have hlam1 : lam 1 = 1 := by
    dsimp [lam]
    have hfilt : (D z).filter (1 ∣ ·) = D z := by
      ext m; simp
    rw [hfilt]
    have hm1 : muSign 1 = 1 := by simp [muSign]
    have hf1 : f 1 = 1 := by simp [f]
    rw [hm1, hf1]
    change 1 * 1 / S * S = 1
    field_simp
  have hlam_abs : ∀ d ∈ D z, |lam d| ≤ 1 := by
    intro d hd
    have hd_sq : Squarefree d := (Finset.mem_filter.mp hd).2.1
    have hd_cop : Nat.Coprime d 6 := (Finset.mem_filter.mp hd).2.2
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    dsimp [lam]
    have hmu : |muSign d| = 1 := by simp [muSign]
    have hf_pos : 0 < f d := f_pos hd_cop
    have hsum_nn : 0 ≤ ∑ m ∈ (D z).filter (d ∣ ·), 1 / g m := by
      apply Finset.sum_nonneg
      intro m hm
      exact le_of_lt (one_div_pos.mpr (g_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2))
    rw [abs_mul, abs_div, abs_mul, hmu, one_mul, abs_of_pos hf_pos, abs_of_pos hS_pos, abs_of_nonneg hsum_nn]
    rw [div_mul_eq_mul_div, div_le_one hS_pos]
    let K := (D (z / d)).filter (fun k => Nat.Coprime k d)
    have hrew : ∑ m ∈ (D z).filter (d ∣ ·), 1 / g m = (1 / g d) * ∑ k ∈ K, 1 / g k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, K, D, Finset.mem_Icc] at hm ⊢
        have hdm : d ∣ m := hm.2
        have hq0 : m / d ≠ 0 := by
          intro h0
          have := Nat.mul_div_cancel' hdm
          rw [h0, mul_zero] at this
          exact hm.1.2.1.ne_zero this.symm
        have hq_sq : Squarefree (m / d) := hm.1.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hdm)
        have hq_cop6 : Nat.Coprime (m / d) 6 := hm.1.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hdm)
        have hq_copd : Nat.Coprime (m / d) d := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne1
          obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have hp1 : p ∣ m / d := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
          have hp2 : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
          have hpp : p * p ∣ m := by
            rw [← Nat.mul_div_cancel' hdm]
            exact Nat.mul_dvd_mul hp2 hp1
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hm.1.2.1 p hpp))
        exact ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hq0, (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [Nat.div_mul_cancel hdm]; exact hm.1.1.2)⟩, hq_sq, hq_cop6⟩, hq_copd⟩
      · intro m1 hm1 m2 hm2 heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm1).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm2).2
        rw [← h1, ← h2, heq]
      · intro k hk
        simp only [Finset.mem_filter, K, D, Finset.mem_Icc] at hk
        refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd_pos⟩
        simp only [Finset.mem_filter, D, Finset.mem_Icc]
        refine ⟨⟨⟨by nlinarith, ?_⟩, ?_, hd_cop.mul_left hk.1.2.2⟩, dvd_mul_right d k⟩
        · exact le_trans (Nat.mul_le_mul_left d hk.1.1.2) (by rw [mul_comm]; exact Nat.div_mul_le_self z d)
        · exact (Nat.squarefree_mul hk.2.symm).mpr ⟨hd_sq, hk.1.2.1⟩
      · intro m hm
        have hdm : d ∣ m := (Finset.mem_filter.mp hm).2
        have hq0 : m / d ≠ 0 := by
          intro h0
          have := Nat.mul_div_cancel' hdm
          rw [h0, mul_zero] at this
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1.ne_zero this.symm
        have hq_copd : Nat.Coprime d (m / d) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne1
          obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
          have hp1 : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
          have hp2 : p ∣ m / d := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
          have hpp : p * p ∣ m := by
            rw [← Nat.mul_div_cancel' hdm]
            exact Nat.mul_dvd_mul hp1 hp2
          exact hp_prime.ne_one (Nat.isUnit_iff.mp ((Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 p hpp))
        conv_lhs => rw [← Nat.mul_div_cancel' hdm]
        rw [g_mul_of_coprime hd_sq.ne_zero hq0 hq_copd]
        ring
    rw [hrew, ← mul_assoc, mul_one_div, ← sum_divisors_inv_g hd_sq hd_cop, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hprod_eq : ∑ x ∈ d.divisors ×ˢ K, (1 / g x.1) * (1 / g x.2) =
        ∑ x ∈ d.divisors ×ˢ K, 1 / g (x.1 * x.2) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_product] at hx
      have ha_dvd : x.1 ∣ d := (Nat.mem_divisors.mp hx.1).1
      have ha0 : x.1 ≠ 0 := fun h => hd_sq.ne_zero (zero_dvd_iff.mp (h ▸ ha_dvd))
      have hk0 : x.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx.2).1).2.1.ne_zero
      have hcop_ak : Nat.Coprime x.1 x.2 :=
        ((Finset.mem_filter.mp hx.2).2.symm).coprime_dvd_left ha_dvd
      rw [g_mul_of_coprime ha0 hk0 hcop_ak]
      ring
    rw [hprod_eq]
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(d.divisors ×ˢ K) := by
      intro x hx y hy heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, K, Finset.mem_filter] at hx hy
      have hx1 : Nat.gcd (x.1 * x.2) d = x.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel x.1 hx.2.2]
        exact Nat.gcd_eq_left hx.1.1
      have hy1 : Nat.gcd (y.1 * y.2) d = y.1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel y.1 hy.2.2]
        exact Nat.gcd_eq_left hy.1.1
      have h1 : x.1 = y.1 := by rw [← hx1, ← hy1, heq]
      have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hd_sq.ne_zero (zero_dvd_iff.mp (h ▸ hx.1.1)))
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (h1 ▸ heq)
      exact Prod.ext h1 h2
    rw [← Finset.sum_image (f := fun r => 1 / g r) hinj]
    dsimp only [S]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨⟨u, k⟩, huk, rfl⟩
      simp only [Finset.mem_product, Nat.mem_divisors, K, Finset.mem_filter, D, Finset.mem_Icc] at huk ⊢
      have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h => hd_sq.ne_zero (zero_dvd_iff.mp (h ▸ huk.1.1)))
      have hu_le : u ≤ d := Nat.le_of_dvd hd_pos huk.1.1
      have huk_cop : Nat.Coprime u k := (huk.2.2.symm).coprime_dvd_left huk.1.1
      refine ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul hu_le huk.2.1.1.2) (by rw [mul_comm]; exact Nat.div_mul_le_self z d)⟩,
        (Nat.squarefree_mul huk_cop).mpr ⟨hd_sq.squarefree_of_dvd huk.1.1, huk.2.1.2.1⟩,
        (hd_cop.coprime_dvd_left huk.1.1).mul_left huk.2.1.2.2⟩
    · intro r hr _
      exact le_of_lt (one_div_pos.mpr (g_pos (Finset.mem_filter.mp hr).2.2))
  -- Step 1: Bound the prime triple count by the quadratic form
  let P : ℕ → ℕ := fun n => n * (n + a) * (n + 6)
  have hquad_ge : (((Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + a).Prime ∧ (n + 6).Prime)).card : ℝ) ≤
      ∑ n ∈ Finset.Icc X (2 * X), (∑ d ∈ (D z).filter (· ∣ P n), lam d) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    calc ∑ _n ∈ (Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + a).Prime ∧ (n + 6).Prime), (1 : ℝ)
        = ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + a).Prime ∧ (n + 6).Prime),
            (∑ d ∈ (D z).filter (· ∣ P n), lam d) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          have hfilt : (D z).filter (· ∣ P n) = {1} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hd, hdvd⟩
              by_contra hd1
              have hd_pos : 0 < d := Nat.pos_of_ne_zero (Finset.mem_filter.mp hd).2.1.ne_zero
              obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hd1
              have hp_le : p ≤ z := le_trans (Nat.le_of_dvd hd_pos hp_dvd) (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
              have hpP : p ∣ n * (n + a) * (n + 6) := dvd_trans hp_dvd hdvd
              rcases hp_prime.dvd_mul.mp hpP with h12 | h3
              · rcases hp_prime.dvd_mul.mp h12 with h1 | h2
                · have := (Nat.prime_dvd_prime_iff_eq hp_prime hn.2.1).mp h1; omega
                · have := (Nat.prime_dvd_prime_iff_eq hp_prime hn.2.2.1).mp h2; omega
              · have := (Nat.prime_dvd_prime_iff_eq hp_prime hn.2.2.2).mp h3; omega
            · rintro rfl
              exact ⟨one_mem_D hz, one_dvd _⟩
          rw [hfilt, Finset.sum_singleton, hlam1, one_pow]
      _ ≤ ∑ n ∈ Finset.Icc X (2 * X), (∑ d ∈ (D z).filter (· ∣ P n), lam d) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro n _ _
          exact sq_nonneg _
  -- Step 2: Expand the quadratic form
  let N : ℕ → ℝ := fun m => (((Finset.Icc X (2 * X)).filter (fun n => m ∣ P n)).card : ℝ)
  have hexpand : ∑ n ∈ Finset.Icc X (2 * X), (∑ d ∈ (D z).filter (· ∣ P n), lam d) ^ 2 =
      ∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 * N (Nat.lcm d1 d2) := by
    have hsq : ∀ n, (∑ d ∈ (D z).filter (· ∣ P n), lam d) ^ 2 =
        ∑ d1 ∈ D z, ∑ d2 ∈ D z, if Nat.lcm d1 d2 ∣ P n then lam d1 * lam d2 else 0 := by
      intro n
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d1 _
      by_cases h1 : d1 ∣ P n
      · simp only [h1, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro d2 _
        by_cases h2 : d2 ∣ P n <;> simp [h1, h2, Nat.lcm_dvd_iff]
      · simp only [h1, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro d2 _
        simp [h1, Nat.lcm_dvd_iff]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d2 _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: Split into main term and error term
  have hmain : ∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 / f (Nat.lcm d1 d2) = 1 / S := by
    have hterm : ∀ d1 ∈ D z, ∀ d2 ∈ D z,
        lam d1 * lam d2 / f (Nat.lcm d1 d2) =
          ∑ r ∈ D z, if r ∣ d1 ∧ r ∣ d2 then g r * (lam d1 / f d1) * (lam d2 / f d2) else 0 := by
      intro d1 hd1 d2 hd2
      have h1sq := (Finset.mem_filter.mp hd1).2.1
      have h2sq := (Finset.mem_filter.mp hd2).2.1
      have h1cop := (Finset.mem_filter.mp hd1).2.2
      have h2cop := (Finset.mem_filter.mp hd2).2.2
      have hgcd_sq : Squarefree (Nat.gcd d1 d2) := h1sq.squarefree_of_dvd (Nat.gcd_dvd_left d1 d2)
      have hf1_ne : f d1 ≠ 0 := ne_of_gt (f_pos h1cop)
      have hf2_ne : f d2 ≠ 0 := ne_of_gt (f_pos h2cop)
      have hflcm_ne : f (Nat.lcm d1 d2) ≠ 0 := by
        apply ne_of_gt
        apply f_pos
        exact (h1cop.mul_left h2cop).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
      have hrel := f_lcm_mul_f_gcd h1sq.ne_zero h2sq.ne_zero
      have hdiv : lam d1 * lam d2 / f (Nat.lcm d1 d2) =
          f (Nat.gcd d1 d2) * (lam d1 / f d1) * (lam d2 / f d2) := by
        have h1 : (f d1 * f d2) / f (Nat.lcm d1 d2) = f (Nat.gcd d1 d2) := by
          rw [div_eq_iff hflcm_ne]; linarith [hrel]
        rw [← h1]
        field_simp
      rw [hdiv, ← sum_divisors_g hgcd_sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, _⟩
        exact ⟨mem_D_of_dvd hd1 hr1, hr1, hr2⟩
      · rintro ⟨_, hr1, hr2⟩
        exact ⟨⟨hr1, hr2⟩, Nat.gcd_ne_zero_left h1sq.ne_zero⟩
    calc ∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 / f (Nat.lcm d1 d2)
        = ∑ d1 ∈ D z, ∑ d2 ∈ D z, ∑ r ∈ D z,
            if r ∣ d1 ∧ r ∣ d2 then g r * (lam d1 / f d1) * (lam d2 / f d2) else 0 := by
          apply Finset.sum_congr rfl
          intro d1 hd1
          apply Finset.sum_congr rfl
          intro d2 hd2
          exact hterm d1 hd1 d2 hd2
      _ = ∑ r ∈ D z, g r * (∑ d ∈ (D z).filter (r ∣ ·), lam d / f d) ^ 2 := by
          rw [Finset.sum_comm]
          trans ∑ d2 ∈ D z, ∑ r ∈ D z, ∑ d1 ∈ D z,
              if r ∣ d1 ∧ r ∣ d2 then g r * (lam d1 / f d1) * (lam d2 / f d2) else 0
          · apply Finset.sum_congr rfl
            intro d2 _
            exact Finset.sum_comm
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro r _
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            simp_rw [Finset.mul_sum, Finset.sum_filter]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro d1 _
            by_cases h1 : r ∣ d1
            · simp only [h1, ↓reduceIte, true_and]
              apply Finset.sum_congr rfl
              intro d2 _
              by_cases h2 : r ∣ d2 <;> simp [h2] <;> ring
            · simp only [h1, ↓reduceIte, false_and]
              simp
      _ = ∑ r ∈ D z, g r * (muSign r / (g r * S)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro r hr
          congr 2
          have hlam_div : ∀ d ∈ (D z).filter (r ∣ ·),
              lam d / f d = (muSign d / S) * ∑ m ∈ (D z).filter (d ∣ ·), 1 / g m := by
            intro d hd
            have hf_ne : f d ≠ 0 := ne_of_gt (f_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.2)
            dsimp [lam]
            field_simp
          rw [Finset.sum_congr rfl hlam_div]
          simp_rw [Finset.mul_sum]
          have hrew2 : ∑ d ∈ (D z).filter (r ∣ ·), ∑ m ∈ (D z).filter (d ∣ ·), (muSign d / S) * (1 / g m) =
              ∑ m ∈ (D z).filter (r ∣ ·), (1 / (g m * S)) * ∑ d ∈ m.divisors.filter (r ∣ ·), muSign d := by
            simp_rw [Finset.sum_filter]
            have hmove : ∀ d, (if r ∣ d then ∑ m ∈ D z, if d ∣ m then (muSign d / S) * (1 / g m) else 0 else 0) =
                ∑ m ∈ D z, if r ∣ d then (if d ∣ m then (muSign d / S) * (1 / g m) else 0) else 0 := by
              intro d; split_ifs <;> simp
            simp_rw [hmove]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m hm
            by_cases hrm : r ∣ m
            · simp only [hrm, ↓reduceIte]
              trans ∑ d ∈ D z, if d ∣ m then (if r ∣ d then (1 / (g m * S)) * muSign d else 0) else 0
              · apply Finset.sum_congr rfl
                intro d _
                by_cases hrd : r ∣ d <;> by_cases hdm : d ∣ m <;> simp [hrd, hdm] <;> ring
              · have hset : (D z).filter (· ∣ m) = m.divisors := by
                  ext d
                  simp only [Finset.mem_filter, Nat.mem_divisors]
                  exact ⟨fun ⟨_, hdm⟩ => ⟨hdm, (Finset.mem_filter.mp hm).2.1.ne_zero⟩,
                    fun ⟨hdm, _⟩ => ⟨mem_D_of_dvd hm hdm, hdm⟩⟩
                rw [← Finset.sum_filter, hset]
                conv_rhs => rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro d _
                split_ifs <;> ring
            · simp only [hrm, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro d _
              by_cases hrd : r ∣ d
              · have hnd : ¬ d ∣ m := fun h => hrm (dvd_trans hrd h)
                simp [hrd, hnd]
              · simp [hrd]
          rw [hrew2]
          have hinner : ∀ m ∈ (D z).filter (r ∣ ·),
              (1 / (g m * S)) * ∑ d ∈ m.divisors.filter (r ∣ ·), muSign d =
                if m = r then muSign r / (g r * S) else 0 := by
            intro m hm
            have hmD := (Finset.mem_filter.mp hm).1
            have hrm := (Finset.mem_filter.mp hm).2
            have hm_sq : Squarefree m := (Finset.mem_filter.mp hmD).2.1
            have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2.1
            have hq_sq : Squarefree (m / r) := hm_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hrm)
            have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sq.ne_zero
            have hsum_d : ∑ d ∈ m.divisors.filter (r ∣ ·), muSign d =
                muSign r * ∑ k ∈ (m / r).divisors, muSign k := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun d _ => d / r) ?_ ?_ ?_ ?_
              · intro d hd
                simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
                refine ⟨?_, hq_sq.ne_zero⟩
                obtain ⟨c, hc⟩ := hd.1.1
                refine ⟨c, ?_⟩
                have h1 : r * (d / r) = d := Nat.mul_div_cancel' hd.2
                have h2 : r * (m / r) = m := Nat.mul_div_cancel' hrm
                have h3 : r * (m / r) = r * ((d / r) * c) := by
                  calc r * (m / r) = m := h2
                    _ = d * c := hc
                    _ = (r * (d / r)) * c := by rw [h1]
                    _ = r * ((d / r) * c) := mul_assoc _ _ _
                exact Nat.eq_of_mul_eq_mul_left hr_pos h3
              · intro d1 hd1 d2 hd2 heq
                have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd1).2
                have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd2).2
                rw [← h1, ← h2, heq]
              · intro k hk
                simp only [Nat.mem_divisors] at hk
                refine ⟨r * k, ?_, Nat.mul_div_cancel_left k hr_pos⟩
                simp only [Finset.mem_filter, Nat.mem_divisors]
                refine ⟨⟨?_, hm_sq.ne_zero⟩, dvd_mul_right r k⟩
                rw [← Nat.mul_div_cancel' hrm]
                exact Nat.mul_dvd_mul_left r hk.1
              · intro d hd
                have hrd := (Finset.mem_filter.mp hd).2
                have hd_sq : Squarefree d := hm_sq.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
                have hq0 : d / r ≠ 0 := by
                  intro h0
                  have := Nat.mul_div_cancel' hrd
                  rw [h0, mul_zero] at this
                  exact hd_sq.ne_zero this.symm
                have hcop_rk : Nat.Coprime r (d / r) := by
                  rw [Nat.coprime_iff_gcd_eq_one]
                  by_contra hne1
                  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
                  have hpp : p * p ∣ d := by
                    rw [← Nat.mul_div_cancel' hrd]
                    exact Nat.mul_dvd_mul (dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)) (dvd_trans hp_dvd (Nat.gcd_dvd_right _ _))
                  exact hp_prime.ne_one (Nat.isUnit_iff.mp (hd_sq p hpp))
                conv_lhs => rw [← Nat.mul_div_cancel' hrd]
                exact muSign_mul_of_coprime hr_sq.ne_zero hq0 hcop_rk
            rw [hsum_d, sum_divisors_muSign hq_sq]
            split_ifs with hq1 hmr hmr
            · subst hmr; ring
            · exfalso
              have := Nat.mul_div_cancel' hrm
              rw [hq1, mul_one] at this
              exact hmr this.symm
            · subst hmr
              exfalso
              exact hq1 (Nat.div_self hr_pos)
            · ring
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
          simp [hr]
      _ = 1 / S := by
          have hterm2 : ∀ r ∈ D z, g r * (muSign r / (g r * S)) ^ 2 = (1 / g r) / S ^ 2 := by
            intro r hr
            have hg_ne : g r ≠ 0 := ne_of_gt (g_pos (Finset.mem_filter.mp hr).2.2)
            have hmu2 : (muSign r) ^ 2 = 1 := by
              unfold muSign
              rw [← pow_mul, mul_comm, pow_mul]
              norm_num
            field_simp
            rw [hmu2]
          rw [Finset.sum_congr rfl hterm2, ← Finset.sum_div]
          change S / S ^ 2 = 1 / S
          field_simp
  -- Step 4: Bound the error term
  have herr : |∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 * (N (Nat.lcm d1 d2) - (X + 1 : ℝ) / f (Nat.lcm d1 d2))| ≤
      (z : ℝ) ^ 4 := by
    calc |∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 * (N (Nat.lcm d1 d2) - (X + 1 : ℝ) / f (Nat.lcm d1 d2))|
        ≤ ∑ d1 ∈ D z, |∑ d2 ∈ D z, lam d1 * lam d2 * (N (Nat.lcm d1 d2) - (X + 1 : ℝ) / f (Nat.lcm d1 d2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d1 ∈ D z, ∑ d2 ∈ D z, |lam d1 * lam d2 * (N (Nat.lcm d1 d2) - (X + 1 : ℝ) / f (Nat.lcm d1 d2))| := by
          apply Finset.sum_le_sum
          intro d1 _
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d1 ∈ D z, ∑ _d2 ∈ D z, (z : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro d1 hd1
          apply Finset.sum_le_sum
          intro d2 hd2
          have h1 := Finset.mem_filter.mp hd1
          have h2 := Finset.mem_filter.mp hd2
          have hlcm_sq : Squarefree (Nat.lcm d1 d2) := squarefree_lcm h1.2.1 h2.2.1
          have hlcm_cop : Nat.Coprime (Nat.lcm d1 d2) 6 :=
            (h1.2.2.mul_left h2.2.2).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
          have happrox := count_mult_approx X (Nat.lcm d1 d2) a hlcm_sq hlcm_cop ha
          have hlcm_le : (Nat.lcm d1 d2 : ℝ) ≤ (z : ℝ) ^ 2 := by
            have h1le : d1 ≤ z := (Finset.mem_Icc.mp h1.1).2
            have h2le : d2 ≤ z := (Finset.mem_Icc.mp h2.1).2
            have hle_nat : Nat.lcm d1 d2 ≤ z * z :=
              le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero h1.2.1.ne_zero) (Nat.pos_of_ne_zero h2.2.1.ne_zero)) (Nat.lcm_dvd_mul d1 d2)) (Nat.mul_le_mul h1le h2le)
            have : (Nat.lcm d1 d2 : ℝ) ≤ (z * z : ℕ) := by exact_mod_cast hle_nat
            simpa [sq] using this
          rw [abs_mul, abs_mul]
          have ha1 := hlam_abs d1 hd1
          have ha2 := hlam_abs d2 hd2
          have hprod_le : |lam d1| * |lam d2| ≤ 1 := by
            calc |lam d1| * |lam d2| ≤ 1 * 1 := mul_le_mul ha1 ha2 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |lam d1| * |lam d2| * |N (Nat.lcm d1 d2) - (X + 1 : ℝ) / f (Nat.lcm d1 d2)|
              ≤ 1 * (z : ℝ) ^ 2 := mul_le_mul hprod_le (le_trans happrox hlcm_le) (abs_nonneg _) zero_le_one
            _ = (z : ℝ) ^ 2 := one_mul _
      _ ≤ (z : ℝ) ^ 4 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard : (D z).card ≤ z := by
            calc (D z).card ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
              _ = z := by simp
          have hcardR : ((D z).card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hcard
          have hz_nn : (0 : ℝ) ≤ z := Nat.cast_nonneg z
          calc ((D z).card : ℝ) * (((D z).card : ℝ) * (z : ℝ) ^ 2)
              ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) :=
                mul_le_mul hcardR (mul_le_mul hcardR le_rfl (by positivity) hz_nn) (by positivity) hz_nn
            _ = (z : ℝ) ^ 4 := by ring
  -- Combine Steps 1-4
  have hsplit : ∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 * N (Nat.lcm d1 d2) =
      (X + 1 : ℝ) * (∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 / f (Nat.lcm d1 d2)) +
      ∑ d1 ∈ D z, ∑ d2 ∈ D z, lam d1 * lam d2 * (N (Nat.lcm d1 d2) - (X + 1 : ℝ) / f (Nat.lcm d1 d2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d2 _
    ring
  rw [hexpand, hsplit, hmain] at hquad_ge
  have herr_le := (abs_le.mp herr).2
  have h1S : (X + 1 : ℝ) * (1 / S) = (X + 1 : ℝ) / S := by ring
  linarith

private lemma sum_lcm_eq_prod {r : ℕ} (hr : Squarefree r) :
    ∑ t ∈ ((r.divisors ×ˢ r.divisors) ×ˢ r.divisors).filter
        (fun t => Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) = r),
        1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) =
      ∏ p ∈ r.primeFactors, (3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3) := by
  induction hn : r.primeFactors.card generalizing r with
  | zero =>
    have hr1 : r = 1 := by
      have hemp : r.primeFactors = ∅ := Finset.card_eq_zero.mp hn
      have := prod_primeFactors_eq_self hr
      rw [hemp, Finset.prod_empty] at this
      exact this.symm
    subst hr1
    simp [Finset.filter_singleton]
  | succ k ih =>
    have hne : r.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    set q := r / p
    have hrq : r = p * q := (Nat.mul_div_cancel' hp_dvd).symm
    have hq_sq : Squarefree q := hr.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hrq⟩
    have hpq_cop : Nat.Coprime p q := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (hr p (hrq ▸ Nat.mul_dvd_mul_left p hdvd)))
    have hp_not_q : p ∉ q.primeFactors := by
      intro hmem
      exact hp_prime.not_dvd_one (hpq_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
    have hpf : r.primeFactors = insert p q.primeFactors := by
      rw [hrq, Nat.primeFactors_mul hp_prime.ne_zero hq_sq.ne_zero, hp_prime.primeFactors]
      ext x; simp
    have hq_card : q.primeFactors.card = k := by
      rw [hpf, Finset.card_insert_of_notMem hp_not_q] at hn
      omega
    rw [hpf, Finset.prod_insert hp_not_q, ← ih hq_sq hq_card]
    let E : Finset (Bool × Bool × Bool) := Finset.univ.erase (false, false, false)
    let Q := ((q.divisors ×ˢ q.divisors) ×ˢ q.divisors).filter
      (fun t => Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) = q)
    let R := ((r.divisors ×ˢ r.divisors) ×ˢ r.divisors).filter
      (fun t => Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) = r)
    let mulB : Bool → ℕ → ℕ := fun b x => if b then p * x else x
    have hE_sum : ∑ e ∈ E, (1 / ((if e.1 then (p : ℝ) else 1) * (if e.2.1 then (p : ℝ) else 1) * (if e.2.2 then (p : ℝ) else 1))) =
        3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 := by
      have htot : ∑ e : Bool × Bool × Bool,
          (1 / ((if e.1 then (p : ℝ) else 1) * (if e.2.1 then (p : ℝ) else 1) * (if e.2.2 then (p : ℝ) else 1))) =
          1 + (3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3) := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
        ring
      have herase := Finset.add_sum_erase Finset.univ
        (fun e : Bool × Bool × Bool => 1 / ((if e.1 then (p : ℝ) else 1) * (if e.2.1 then (p : ℝ) else 1) * (if e.2.2 then (p : ℝ) else 1)))
        (Finset.mem_univ (false, false, false))
      simp only [Bool.false_eq_true, ite_false, mul_one, div_one] at herase
      dsimp [E]
      linarith
    rw [← hE_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    have hlcm_mulB : ∀ (b1 b2 b3 : Bool) (a b c : ℕ),
        a ∣ q → b ∣ q → c ∣ q → (b1 = true ∨ b2 = true ∨ b3 = true) →
        Nat.lcm (mulB b1 a) (Nat.lcm (mulB b2 b) (mulB b3 c)) = p * Nat.lcm a (Nat.lcm b c) := by
      intro b1 b2 b3 a b c ha hb hc hor
      have ha_cop : Nat.Coprime p a := hpq_cop.coprime_dvd_right ha
      have hb_cop : Nat.Coprime p b := hpq_cop.coprime_dvd_right hb
      have hc_cop : Nat.Coprime p c := hpq_cop.coprime_dvd_right hc
      have h1 : ∀ (b : Bool) (x : ℕ), Nat.Coprime p x → mulB b x = (if b then p else 1) * x := by
        intro b x _; cases b <;> simp [mulB]
      rw [h1 b1 a ha_cop, h1 b2 b hb_cop, h1 b3 c hc_cop]
      have hcop_pair : ∀ (u1 u2 v1 v2 : ℕ), (u1 = 1 ∨ u1 = p) → (u2 = 1 ∨ u2 = p) →
          Nat.Coprime p v1 → Nat.Coprime p v2 →
          Nat.lcm (u1 * v1) (u2 * v2) = Nat.lcm u1 u2 * Nat.lcm v1 v2 := by
        intro u1 u2 v1 v2 hu1 hu2 hv1 hv2
        apply Nat.dvd_antisymm
        · apply Nat.lcm_dvd
          · exact Nat.mul_dvd_mul (Nat.dvd_lcm_left u1 u2) (Nat.dvd_lcm_left v1 v2)
          · exact Nat.mul_dvd_mul (Nat.dvd_lcm_right u1 u2) (Nat.dvd_lcm_right v1 v2)
        · have hcu : Nat.Coprime (Nat.lcm u1 u2) (Nat.lcm v1 v2) := by
            have hu_dvd : Nat.lcm u1 u2 ∣ p := Nat.lcm_dvd (by rcases hu1 with rfl | rfl <;> simp) (by rcases hu2 with rfl | rfl <;> simp)
            have hv_cop : Nat.Coprime p (Nat.lcm v1 v2) := (hv1.mul_right hv2).coprime_dvd_right (Nat.lcm_dvd_mul v1 v2)
            exact hv_cop.coprime_dvd_left hu_dvd
          apply hcu.mul_dvd_of_dvd_of_dvd
          · apply Nat.lcm_dvd
            · exact dvd_trans (dvd_mul_right u1 v1) (Nat.dvd_lcm_left _ _)
            · exact dvd_trans (dvd_mul_right u2 v2) (Nat.dvd_lcm_right _ _)
          · apply Nat.lcm_dvd
            · exact dvd_trans (dvd_mul_left v1 u1) (Nat.dvd_lcm_left _ _)
            · exact dvd_trans (dvd_mul_left v2 u2) (Nat.dvd_lcm_right _ _)
      have hbc_cop : Nat.Coprime p (Nat.lcm b c) := (hb_cop.mul_right hc_cop).coprime_dvd_right (Nat.lcm_dvd_mul b c)
      rw [hcop_pair _ _ b c (by cases b2 <;> simp) (by cases b3 <;> simp) hb_cop hc_cop]
      have hlcm_u23 : Nat.lcm (if b2 then p else 1) (if b3 then p else 1) = 1 ∨
          Nat.lcm (if b2 then p else 1) (if b3 then p else 1) = p := by
        cases b2 <;> cases b3 <;> simp
      rw [hcop_pair _ _ a (Nat.lcm b c) (by cases b1 <;> simp) hlcm_u23 ha_cop hbc_cop]
      congr 1
      cases b1 <;> cases b2 <;> cases b3 <;>
        simp only [ite_true, ite_false, Bool.false_eq_true, Nat.lcm_self, Nat.lcm_one_left,
          Nat.lcm_one_right] at hor ⊢ <;>
        first | rfl | exact absurd hor (by decide)
    refine Finset.sum_bij (fun x _ => ((mulB x.1.1 x.2.1.1, mulB x.1.2.1 x.2.1.2), mulB x.1.2.2 x.2.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, E, Q, R, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, Nat.mem_divisors] at hx ⊢
      have hor : x.1.1 = true ∨ x.1.2.1 = true ∨ x.1.2.2 = true := by
        rcases x with ⟨⟨b1, b2, b3⟩, _⟩
        cases b1 <;> cases b2 <;> cases b3 <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd rfl hx.1
      have hdiv : ∀ (b : Bool) (y : ℕ), y ∣ q → mulB b y ∣ r := by
        intro b y hy
        rw [hrq]
        cases b
        · simp only [mulB, Bool.false_eq_true, ↓reduceIte]; exact dvd_mul_of_dvd_right hy p
        · simp only [mulB, ↓reduceIte]; exact Nat.mul_dvd_mul_left p hy
      refine ⟨⟨⟨⟨hdiv _ _ hx.2.1.1.1.1, hr.ne_zero⟩, ⟨hdiv _ _ hx.2.1.1.2.1, hr.ne_zero⟩⟩,
        ⟨hdiv _ _ hx.2.1.2.1, hr.ne_zero⟩⟩, ?_⟩
      rw [hlcm_mulB _ _ _ _ _ _ hx.2.1.1.1.1 hx.2.1.1.2.1 hx.2.1.2.1 hor, hx.2.2, ← hrq]
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_product, Q, Finset.mem_filter, Nat.mem_divisors] at hx1 hx2
      have hrec : ∀ (b1 b2 : Bool) (y1 y2 : ℕ), y1 ∣ q → y2 ∣ q → mulB b1 y1 = mulB b2 y2 → b1 = b2 ∧ y1 = y2 := by
        intro b1 b2 y1 y2 hy1 hy2 h
        have hnd1 : ¬ p ∣ y1 := fun hd => hp_prime.not_dvd_one (hpq_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans hd hy1))
        have hnd2 : ¬ p ∣ y2 := fun hd => hp_prime.not_dvd_one (hpq_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans hd hy2))
        cases b1 <;> cases b2 <;> simp only [mulB, Bool.false_eq_true, ite_true, ite_false] at h
        · exact ⟨rfl, h⟩
        · exact absurd (h ▸ dvd_mul_right p y2) hnd1
        · exact absurd (h.symm ▸ dvd_mul_right p y1) hnd2
        · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp_prime.pos h⟩
      have h1 := hrec _ _ _ _ hx1.2.1.1.1.1 hx2.2.1.1.1.1 (congr_arg (fun t => t.1.1) heq)
      have h2 := hrec _ _ _ _ hx1.2.1.1.2.1 hx2.2.1.1.2.1 (congr_arg (fun t => t.1.2) heq)
      have h3 := hrec _ _ _ _ hx1.2.1.2.1 hx2.2.1.2.1 (congr_arg (fun t => t.2) heq)
      rcases x1 with ⟨⟨b1, b2, b3⟩, ⟨⟨a1, c1⟩, d1⟩⟩
      rcases x2 with ⟨⟨b1', b2', b3'⟩, ⟨⟨a2, c2⟩, d2⟩⟩
      dsimp at h1 h2 h3
      rw [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · intro t ht
      simp only [R, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at ht
      let b1 := decide (p ∣ t.1.1)
      let b2 := decide (p ∣ t.1.2)
      let b3 := decide (p ∣ t.2)
      let a := if p ∣ t.1.1 then t.1.1 / p else t.1.1
      let b := if p ∣ t.1.2 then t.1.2 / p else t.1.2
      let c := if p ∣ t.2 then t.2 / p else t.2
      have hback : ∀ (y : ℕ), mulB (decide (p ∣ y)) (if p ∣ y then y / p else y) = y := by
        intro y
        by_cases hy : p ∣ y
        · simp [mulB, hy, Nat.mul_div_cancel' hy]
        · simp [mulB, hy]
      have hdivq : ∀ (y : ℕ), y ∣ r → (if p ∣ y then y / p else y) ∣ q := by
        intro y hy
        rw [hrq] at hy
        by_cases hpy : p ∣ y
        · simp only [hpy, ↓reduceIte]
          obtain ⟨c, hc⟩ := hy
          refine ⟨c, ?_⟩
          have h1 : p * (y / p) = y := Nat.mul_div_cancel' hpy
          have h2 : p * q = p * ((y / p) * c) := by
            calc p * q = y * c := hc
              _ = (p * (y / p)) * c := by rw [h1]
              _ = p * ((y / p) * c) := mul_assoc _ _ _
          exact Nat.eq_of_mul_eq_mul_left hp_prime.pos h2
        · simp only [hpy, ↓reduceIte]
          exact (hp_prime.coprime_iff_not_dvd.mpr hpy).symm.dvd_of_dvd_mul_left hy
      have hor : b1 = true ∨ b2 = true ∨ b3 = true := by
        by_contra hnone
        push_neg at hnone
        have h1 : ¬ p ∣ t.1.1 := by simpa [b1] using hnone.1
        have h2 : ¬ p ∣ t.1.2 := by simpa [b2] using hnone.2.1
        have h3 : ¬ p ∣ t.2 := by simpa [b3] using hnone.2.2
        have hcop : Nat.Coprime p (t.1.1 * (t.1.2 * t.2)) :=
          (hp_prime.coprime_iff_not_dvd.mpr h1).mul_right
            ((hp_prime.coprime_iff_not_dvd.mpr h2).mul_right (hp_prime.coprime_iff_not_dvd.mpr h3))
        have hdvd_lcm : Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) ∣ t.1.1 * (t.1.2 * t.2) :=
          dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul_left _ (Nat.lcm_dvd_mul _ _))
        have hp_dvd_prod : p ∣ t.1.1 * (t.1.2 * t.2) := dvd_trans (ht.2 ▸ hp_dvd) hdvd_lcm
        exact hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_dvd_prod)
      have haq : a ∣ q := hdivq _ ht.1.1.1.1
      have hbq : b ∣ q := hdivq _ ht.1.1.2.1
      have hcq : c ∣ q := hdivq _ ht.1.2.1
      have hlcm_q : Nat.lcm a (Nat.lcm b c) = q := by
        have h1 := hlcm_mulB b1 b2 b3 a b c haq hbq hcq hor
        rw [hback, hback, hback, ht.2, hrq] at h1
        exact (Nat.eq_of_mul_eq_mul_left hp_prime.pos h1).symm
      refine ⟨((b1, b2, b3), ((a, b), c)), ?_, ?_⟩
      · simp only [Finset.mem_product, E, Q, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, Nat.mem_divisors]
        refine ⟨?_, ⟨⟨⟨⟨haq, hq_sq.ne_zero⟩, ⟨hbq, hq_sq.ne_zero⟩⟩, ⟨hcq, hq_sq.ne_zero⟩⟩, hlcm_q⟩⟩
        intro heq
        have hb1 : b1 = false := congr_arg Prod.fst heq
        have hb2 : b2 = false := congr_arg (fun u => u.2.1) heq
        have hb3 : b3 = false := congr_arg (fun u => u.2.2) heq
        simp [hb1, hb2, hb3] at hor
      · dsimp only [b1, b2, b3, a, b, c]
        rw [hback, hback, hback]
    · intro x _
      rcases x with ⟨⟨b1, b2, b3⟩, ⟨⟨a, b⟩, c⟩⟩
      dsimp [mulB]
      cases b1 <;> cases b2 <;> cases b3 <;> simp <;> ring

private lemma inv_g_ge_prod_three {r : ℕ} (hcop : Nat.Coprime r 6) :
    ∏ p ∈ r.primeFactors, (3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3) ≤ 1 / g r := by
  unfold g
  rw [one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  · intro p hp
    have h5 := prime_ge_five_of_mem_primeFactors hcop hp
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast h5
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    rw [← one_div, le_div_iff₀ (by linarith)]
    have hden : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
    rw [show (3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3) * ((p : ℝ) / 3 - 1) =
        ((3 * (p : ℝ) ^ 2 + 3 * p + 1) * (p - 3)) / (3 * (p : ℝ) ^ 3) by field_simp]
    rw [div_le_one (by positivity)]
    nlinarith

private lemma sum_inv_cube_le_S (y : ℕ) :
    (∑ n ∈ D y, 1 / (n : ℝ)) ^ 3 ≤ ∑ r ∈ D (y ^ 3), 1 / g r := by
  have hcube : (∑ n ∈ D y, 1 / (n : ℝ)) ^ 3 =
      ∑ t ∈ (D y ×ˢ D y) ×ˢ D y, 1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_product]
    rw [pow_succ, sq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    ring
  rw [hcube]
  have hmaps : ∀ t ∈ (D y ×ˢ D y) ×ˢ D y, Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) ∈ D (y ^ 3) := by
    intro t ht
    simp only [Finset.mem_product, D, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    have h1 := ht.1.1; have h2 := ht.1.2; have h3 := ht.2
    have hpos1 : 0 < t.1.1 := by omega
    have hpos2 : 0 < t.1.2 := by omega
    have hpos3 : 0 < t.2 := by omega
    have hlcm_dvd : Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) ∣ t.1.1 * (t.1.2 * t.2) :=
      dvd_trans (Nat.lcm_dvd_mul _ _) (Nat.mul_dvd_mul_left _ (Nat.lcm_dvd_mul _ _))
    have hlcm_pos : 0 < Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (Nat.lcm_ne_zero (by omega) (by omega)))
    refine ⟨⟨hlcm_pos, ?_⟩, ?_, ?_⟩
    · have hle1 : Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) ≤ t.1.1 * (t.1.2 * t.2) :=
        Nat.le_of_dvd (by positivity) hlcm_dvd
      have hle2 : t.1.1 * (t.1.2 * t.2) ≤ y * (y * y) :=
        Nat.mul_le_mul h1.1.2 (Nat.mul_le_mul h2.1.2 h3.1.2)
      calc Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) ≤ y * (y * y) := le_trans hle1 hle2
        _ = y ^ 3 := by ring
    · exact squarefree_lcm h1.2.1 (squarefree_lcm h2.2.1 h3.2.1)
    · exact (h1.2.2.mul_left (h2.2.2.mul_left h3.2.2)).coprime_dvd_left hlcm_dvd
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro r hr
  have hr_sq : Squarefree r := (Finset.mem_filter.mp hr).2.1
  have hr_cop : Nat.Coprime r 6 := (Finset.mem_filter.mp hr).2.2
  calc ∑ t ∈ ((D y ×ˢ D y) ×ˢ D y).filter (fun t => Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) = r),
          1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))
      ≤ ∑ t ∈ ((r.divisors ×ˢ r.divisors) ×ˢ r.divisors).filter
          (fun t => Nat.lcm t.1.1 (Nat.lcm t.1.2 t.2) = r),
          1 / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at ht ⊢
          refine ⟨⟨⟨⟨?_, hr_sq.ne_zero⟩, ⟨?_, hr_sq.ne_zero⟩⟩, ⟨?_, hr_sq.ne_zero⟩⟩, ht.2⟩
          · rw [← ht.2]; exact Nat.dvd_lcm_left _ _
          · rw [← ht.2]; exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
          · rw [← ht.2]; exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
        · intro t _ _
          positivity
    _ = ∏ p ∈ r.primeFactors, (3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3) :=
        sum_lcm_eq_prod hr_sq
    _ ≤ 1 / g r := inv_g_ge_prod_three hr_cop

private lemma sum_inv_sq_le_two (y : ℕ) :
    ∑ k ∈ Finset.Icc 1 y, 1 / (k : ℝ) ^ 2 ≤ 2 := by
  by_cases hy : y = 0
  · subst hy; simp
  have hstrong : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, 1 / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have ihm := ih hm1
        have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have h1 : (0 : ℝ) < m := by linarith
          have h2 : (0 : ℝ) < m + 1 := by linarith
          have h1ne : (m : ℝ) ≠ 0 := ne_of_gt h1
          have h2ne : (m : ℝ) + 1 ≠ 0 := ne_of_gt h2
          have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp
            ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
  have h1 := hstrong y (by omega)
  have hy_pos : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
  linarith

private lemma sum_inv_harmonic_ge_log (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlog_step : Real.log (((N + 1 : ℕ) : ℝ) + 1) - Real.log ((N : ℝ) + 1) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.log_div (by linarith) (by linarith)]
      have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (N : ℝ) + 1 + 1) hN1)
      have hN1_ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1
      have heq : ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by
        field_simp
        ring
      linarith
    linarith

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.cons_induction with
  | empty => simp [squarefree_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha_p : a.Prime := hs a (Finset.mem_cons_self a s)
    have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_cons_of_mem hp)
    have hcop_as : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_p : p.Prime := hs_p p hp
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_p hp_p).mpr hne
    exact (Nat.squarefree_mul hcop_as).mpr ⟨ha_p.squarefree, ih hs_p⟩

private lemma sum_inv_D_ge_log (y : ℕ) :
    (1 / 12 : ℝ) * Real.log (((y / 6 : ℕ) : ℝ) + 1) ≤ ∑ n ∈ D y, 1 / (n : ℝ) := by
  let M := (Finset.Icc 1 y).filter (fun m => Nat.Coprime m 6)
  have h1 : (1 / 6 : ℝ) * Real.log (((y / 6 : ℕ) : ℝ) + 1) ≤ ∑ m ∈ M, 1 / (m : ℝ) := by
    calc (1 / 6 : ℝ) * Real.log (((y / 6 : ℕ) : ℝ) + 1)
        ≤ (1 / 6 : ℝ) * ∑ j ∈ Finset.Icc 1 (y / 6), 1 / (j : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_inv_harmonic_ge_log (y / 6)) (by norm_num)
      _ = ∑ j ∈ Finset.Icc 1 (y / 6), 1 / (6 * (j : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ ∑ j ∈ Finset.Icc 1 (y / 6), 1 / ((6 * j - 5 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          apply one_div_le_one_div_of_le
          · have : 1 ≤ 6 * j - 5 := by omega
            exact_mod_cast (by omega : 0 < 6 * j - 5)
          · have : 6 * j - 5 ≤ 6 * j := by omega
            have hcast : ((6 * j - 5 : ℕ) : ℝ) ≤ ((6 * j : ℕ) : ℝ) := by exact_mod_cast this
            simpa using hcast
      _ = ∑ m ∈ (Finset.Icc 1 (y / 6)).image (fun j : ℕ => (6 * j - 5 : ℕ)), 1 / (m : ℝ) :=
          (Finset.sum_image (f := fun m : ℕ => 1 / (m : ℝ)) (g := fun j : ℕ => (6 * j - 5 : ℕ)) (by
            intro j1 hj1 j2 hj2 heq
            dsimp only at heq
            have h1 := (Finset.mem_Icc.mp (Finset.mem_coe.mp hj1)).1
            have h2 := (Finset.mem_Icc.mp (Finset.mem_coe.mp hj2)).1
            omega)).symm
      _ ≤ ∑ m ∈ M, 1 / (m : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            simp only [Finset.mem_Icc, M, Finset.mem_filter] at hj ⊢
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [Nat.coprime_comm]
            have hmod : (6 * j - 5) % 6 = 1 := by
              have : 6 * j - 5 = 6 * (j - 1) + 1 := by omega
              rw [this]
              omega
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hmod]
            simp
          · intro m _ _
            positivity
  have h2 : ∑ m ∈ M, 1 / (m : ℝ) ≤ (∑ s ∈ D y, 1 / (s : ℝ)) * (∑ k ∈ Finset.Icc 1 y, 1 / (k : ℝ) ^ 2) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let splitSq : ℕ → ℕ × ℕ := fun m =>
      (∏ p ∈ m.primeFactors, p ^ (m.factorization p % 2),
       ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2))
    have hsplit_mul : ∀ m ∈ M, (splitSq m).1 * (splitSq m).2 ^ 2 = m := by
      intro m hm
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
      dsimp [splitSq]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      have hfac := Nat.factorization_prod_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [← hfac]
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hinj : Set.InjOn splitSq (M : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      rw [← hsplit_mul m1 (Finset.mem_coe.mp hm1), ← hsplit_mul m2 (Finset.mem_coe.mp hm2), heq]
    have hcast_eq : ∑ m ∈ M, 1 / (m : ℝ) =
        ∑ m ∈ M, (1 / ((splitSq m).1 : ℝ)) * (1 / ((splitSq m).2 : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmul := hsplit_mul m hm
      have hmulR : ((splitSq m).1 : ℝ) * ((splitSq m).2 : ℝ) ^ 2 = (m : ℝ) := by exact_mod_cast hmul
      rw [← hmulR]
      ring
    rw [hcast_eq, ← Finset.sum_image (f := fun x : ℕ × ℕ => (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ) ^ 2)) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      have hmIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hm_cop := (Finset.mem_filter.mp hm).2
      have hmul := hsplit_mul m hm
      have hs_dvd : (splitSq m).1 ∣ m := ⟨(splitSq m).2 ^ 2, hmul.symm⟩
      have hk_dvd : (splitSq m).2 ∣ m := ⟨(splitSq m).1 * (splitSq m).2, by
        conv_lhs => rw [← hmul]
        ring⟩
      have hm_pos : 0 < m := by omega
      have hs_pos : 0 < (splitSq m).1 := Nat.pos_of_dvd_of_pos hs_dvd hm_pos
      have hk_pos : 0 < (splitSq m).2 := Nat.pos_of_dvd_of_pos hk_dvd hm_pos
      simp only [Finset.mem_product, D, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hs_pos, le_trans (Nat.le_of_dvd hm_pos hs_dvd) hmIcc.2⟩, ?_, hm_cop.coprime_dvd_left hs_dvd⟩,
        ⟨hk_pos, le_trans (Nat.le_of_dvd hm_pos hk_dvd) hmIcc.2⟩⟩
      -- Show (splitSq m).1 is squarefree
      dsimp [splitSq]
      have hprod_sub : ∏ p ∈ m.primeFactors, p ^ (m.factorization p % 2) =
          ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p % 2 = 1), p := by
        rw [← Finset.prod_subset (Finset.filter_subset (fun p => m.factorization p % 2 = 1) m.primeFactors)]
        · apply Finset.prod_congr rfl
          intro p hp
          have h1 : m.factorization p % 2 = 1 := (Finset.mem_filter.mp hp).2
          rw [h1, pow_one]
        · intro p hp hnot
          have h0 : m.factorization p % 2 = 0 := by
            have : m.factorization p % 2 ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
            omega
          rw [h0, pow_zero]
      rw [hprod_sub]
      exact squarefree_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    · intro x _ _
      positivity
  have hsq2 := sum_inv_sq_le_two y
  have hD_nn : 0 ≤ ∑ s ∈ D y, 1 / (s : ℝ) := by
    apply Finset.sum_nonneg
    intro s _
    positivity
  have h3 : ∑ m ∈ M, 1 / (m : ℝ) ≤ 2 * ∑ s ∈ D y, 1 / (s : ℝ) := by
    calc ∑ m ∈ M, 1 / (m : ℝ)
        ≤ (∑ s ∈ D y, 1 / (s : ℝ)) * (∑ k ∈ Finset.Icc 1 y, 1 / (k : ℝ) ^ 2) := h2
      _ ≤ (∑ s ∈ D y, 1 / (s : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsq2 hD_nn
      _ = 2 * ∑ s ∈ D y, 1 / (s : ℝ) := mul_comm _ _
  linarith

private lemma triples_div_scale_tendsto_zero (a : ℕ) (ha : a = 2 ∨ a = 4) :
    Tendsto (fun X : ℕ =>
      (((Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + a).Prime ∧ (n + 6).Prime)).card : ℝ) /
        OMA.S_mo_217526.scale X) atTop (𝓝 0) := by
  let T : ℕ → ℝ := fun X =>
    (((Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + a).Prime ∧ (n + 6).Prime)).card : ℝ)
  let U : ℕ → ℝ := fun X =>
    ((X + 1 : ℝ) / (X : ℝ)) * ((360 : ℝ) ^ 3 / Real.log (X : ℝ)) +
    (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (1 / 5 : ℝ)
  have hU_tendsto : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => ((X + 1 : ℝ) / (X : ℝ))) atTop (𝓝 1) := by
      have hrew : (fun X : ℕ => (X + 1 : ℝ) / (X : ℝ)) =ᶠ[atTop] (fun X : ℕ => 1 + 1 / (X : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with X hX
        have hXpos : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
        field_simp
      rw [Filter.tendsto_congr' hrew]
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : Tendsto (fun X : ℕ => (360 : ℝ) ^ 3 / Real.log (X : ℝ)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hlog
    have h3 : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (1 / 5 : ℝ)) atTop (𝓝 0) := by
      have hlo : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
        simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
      have hsq : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 10 : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa using hlo.pow 2
      have hcomp := hsq.comp tendsto_natCast_atTop_atTop
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
      dsimp
      rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hX_nn]
      norm_num
    have hprod : Tendsto (fun X : ℕ => ((X + 1 : ℝ) / (X : ℝ)) * ((360 : ℝ) ^ 3 / Real.log (X : ℝ))) atTop (𝓝 0) := by
      simpa using h1.mul h2
    simpa [U] using hprod.add h3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_tendsto
  · filter_upwards [Filter.eventually_ge_atTop 2] with X hX
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hscale_pos : 0 < OMA.S_mo_217526.scale X := by
      unfold OMA.S_mo_217526.scale
      positivity
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hscale_pos)
  · have hlog_large : ∀ᶠ X : ℕ in atTop, 30 * Real.log 12 ≤ Real.log (X : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
    filter_upwards [Filter.eventually_ge_atTop (2 ^ 15), hlog_large] with X hX hXlog
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hscale_pos : 0 < OMA.S_mo_217526.scale X := by
      unfold OMA.S_mo_217526.scale
      positivity
    let y : ℕ := Nat.floor ((X : ℝ) ^ (1 / 15 : ℝ))
    let z : ℕ := y ^ 3
    have hrpow_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 15 : ℝ) := by
      have hX2 : ((2 : ℝ) ^ (15 : ℝ)) ≤ (X : ℝ) := by
        rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hX
      calc (2 : ℝ) = ((2 : ℝ) ^ (15 : ℝ)) ^ (1 / 15 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (X : ℝ) ^ (1 / 15 : ℝ) := Real.rpow_le_rpow (by positivity) hX2 (by norm_num)
    have hy_ge2 : 2 ≤ y := Nat.le_floor hrpow_ge2
    have hz_ge1 : 1 ≤ z := by
      dsimp [z]
      exact one_le_pow₀ (by omega)
    have hy_le : (y : ℝ) ≤ (X : ℝ) ^ (1 / 15 : ℝ) := Nat.floor_le (by positivity)
    have hz_le_rpow : (z : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      dsimp [z]
      push_cast
      calc (y : ℝ) ^ 3 ≤ ((X : ℝ) ^ (1 / 15 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le 3
        _ = (X : ℝ) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 15 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hX_pos)]
          norm_num
    have hz_lt_X : z < X := by
      have h1 : (X : ℝ) ^ (1 / 5 : ℝ) < (X : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (X : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < X)) (by norm_num)
      have : (z : ℝ) < (X : ℝ) := lt_of_le_of_lt hz_le_rpow h1
      exact_mod_cast this
    have hsel := selberg_upper_bound X z a hz_ge1 hz_lt_X ha
    have hS_lb : (Real.log (X : ℝ) / 360) ^ 3 ≤ ∑ r ∈ D z, 1 / g r := by
      have h1 := sum_inv_cube_le_S y
      have h2 := sum_inv_D_ge_log y
      have hy_lb : (X : ℝ) ^ (1 / 15 : ℝ) / 2 ≤ (y : ℝ) := by
        have hlt : (X : ℝ) ^ (1 / 15 : ℝ) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
        have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge2
        linarith
      have hy6_lb : (X : ℝ) ^ (1 / 15 : ℝ) / 12 ≤ ((y / 6 : ℕ) : ℝ) + 1 := by
        have hdiv : y < 6 * (y / 6 + 1) := by omega
        have hdivR : (y : ℝ) < 6 * (((y / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
        linarith
      have hlog_y6 : Real.log (X : ℝ) / 30 ≤ Real.log (((y / 6 : ℕ) : ℝ) + 1) := by
        have h12 : Real.log ((X : ℝ) ^ (1 / 15 : ℝ) / 12) ≤ Real.log (((y / 6 : ℕ) : ℝ) + 1) :=
          Real.log_le_log (by positivity) hy6_lb
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX_pos] at h12
        linarith
      have hD_lb : Real.log (X : ℝ) / 360 ≤ ∑ n ∈ D y, 1 / (n : ℝ) := by
        linarith
      calc (Real.log (X : ℝ) / 360) ^ 3
          ≤ (∑ n ∈ D y, 1 / (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hD_lb 3
        _ ≤ ∑ r ∈ D z, 1 / g r := h1
    have hS_pos : 0 < ∑ r ∈ D z, 1 / g r := lt_of_lt_of_le (by positivity) hS_lb
    have hmain_le : (X + 1 : ℝ) / (∑ r ∈ D z, 1 / g r) ≤ (X + 1 : ℝ) / (Real.log (X : ℝ) / 360) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hS_lb
    have hz4_le : (z : ℝ) ^ 4 ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by
      calc (z : ℝ) ^ 4 ≤ ((X : ℝ) ^ (1 / 5 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_rpow 4
        _ = (X : ℝ) ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 5 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hX_pos)]
          norm_num
    have hT_le : T X ≤ (X + 1 : ℝ) / (Real.log (X : ℝ) / 360) ^ 3 + (X : ℝ) ^ (4 / 5 : ℝ) := by
      dsimp [T]
      linarith
    have hdiv_le : T X / OMA.S_mo_217526.scale X ≤
        ((X + 1 : ℝ) / (Real.log (X : ℝ) / 360) ^ 3 + (X : ℝ) ^ (4 / 5 : ℝ)) / OMA.S_mo_217526.scale X :=
      div_le_div_of_nonneg_right hT_le (le_of_lt hscale_pos)
    refine le_trans hdiv_le (le_of_eq ?_)
    dsimp [U, OMA.S_mo_217526.scale]
    have hrpow_split : (X : ℝ) = (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    have hX_ne : (X : ℝ) ≠ 0 := ne_of_gt hX_pos
    have hX45 : (X : ℝ) ^ (4 / 5 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hX_pos _)
    have hX15 : (X : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hX_pos _)
    have hlog_ne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlog_pos
    rw [add_div]
    congr 1
    · field_simp
    · calc (X : ℝ) ^ (4 / 5 : ℝ) / ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          = ((X : ℝ) ^ (4 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2) / (X : ℝ) := div_div_eq_mul_div _ _ _
        _ = ((X : ℝ) ^ (4 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2) /
              ((X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)) := by rw [← hrpow_split]
        _ = (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (1 / 5 : ℝ) := by field_simp

end OMA.S_mo_217526_Proof

theorem OMA.solution : type_of% @OMA.S_mo_217526.main := by
  classical
  intro A hA h2 h6
  have hgaps2_eq : (fun X => OMA.S_mo_217526.gaps 2 X) =ᶠ[atTop] (fun X => OMA.S_mo_217526.pairs 2 X) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with X hX
    unfold OMA.S_mo_217526.gaps OMA.S_mo_217526.pairs OMA.S_mo_217526.cnt
    dsimp only
    apply congr_arg (Nat.cast : ℕ → ℝ)
    apply congr_arg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, and_true]
    constructor
    · intro h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · intro h
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
      intro j hj1 hj2 hpj
      have hj : j = 1 := by omega
      subst hj
      have hp_odd : p % 2 = 1 := by
        rcases h.2.2.1.eq_two_or_odd with hp2 | hpodd
        · omega
        · exact hpodd
      have h2dvd : 2 ∣ p + 1 := by omega
      have hge4 : 4 ≤ p + 1 := by omega
      rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpj).mp h2dvd with h2eq
      omega
  have hgaps2_tendsto : Tendsto (fun X => OMA.S_mo_217526.gaps 2 X / OMA.S_mo_217526.scale X) atTop (𝓝 A) := by
    refine h2.congr' ?_
    filter_upwards [hgaps2_eq] with X hX
    rw [hX]
  let T2 : ℕ → ℝ := fun X =>
    (((Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime)).card : ℝ)
  let T4 : ℕ → ℝ := fun X =>
    (((Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + 4).Prime ∧ (n + 6).Prime)).card : ℝ)
  have hgaps6_bounds : ∀ᶠ X : ℕ in atTop,
      OMA.S_mo_217526.pairs 6 X - (T2 X + T4 X) ≤ OMA.S_mo_217526.gaps 6 X ∧
      OMA.S_mo_217526.gaps 6 X ≤ OMA.S_mo_217526.pairs 6 X := by
    filter_upwards [Filter.eventually_ge_atTop 5] with X hX
    let S_pairs := (Finset.Icc X (2 * X)).filter (fun p => p + 6 ≤ 2 * X ∧ p.Prime ∧ (p + 6).Prime ∧ True)
    let S_gaps := (Finset.Icc X (2 * X)).filter (fun p => p + 6 ≤ 2 * X ∧ p.Prime ∧ (p + 6).Prime ∧
      ∀ j : ℕ, 0 < j → j < 6 → ¬ (p + j).Prime)
    let S_t2 := (Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime)
    let S_t4 := (Finset.Icc X (2 * X)).filter (fun n => n.Prime ∧ (n + 4).Prime ∧ (n + 6).Prime)
    have hsub : S_gaps ⊆ S_pairs := by
      intro p hp
      simp only [S_gaps, S_pairs, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, trivial⟩
    have hdiff_sub : S_pairs \ S_gaps ⊆ S_t2 ∪ S_t4 := by
      intro p hp
      simp only [Finset.mem_sdiff, S_pairs, S_gaps, S_t2, S_t4, Finset.mem_union,
        Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hp_mem : X ≤ p ∧ p ≤ 2 * X := hp.1.1
      have hp_prime : p.Prime := hp.1.2.2.1
      have hp6_prime : (p + 6).Prime := hp.1.2.2.2.1
      have hex : ∃ j : ℕ, 0 < j ∧ j < 6 ∧ (p + j).Prime := by
        by_contra hnone
        push_neg at hnone
        exact hp.2 ⟨hp_mem, hp.1.2.1, hp_prime, hp6_prime, hnone⟩
      obtain ⟨j, hj1, hj6, hpj⟩ := hex
      have hp_odd : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with hp2 | hpodd
        · omega
        · exact hpodd
      have hj_even : j % 2 = 0 := by
        by_contra hjodd
        have h2dvd : 2 ∣ p + j := by omega
        have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpj).mp h2dvd
        omega
      have hj24 : j = 2 ∨ j = 4 := by omega
      rcases hj24 with rfl | rfl
      · exact Or.inl ⟨hp_mem, hp_prime, hpj, hp6_prime⟩
      · exact Or.inr ⟨hp_mem, hp_prime, hpj, hp6_prime⟩
    have hcard_upper : S_gaps.card ≤ S_pairs.card := Finset.card_le_card hsub
    have hcard_lower : S_pairs.card ≤ S_gaps.card + (S_t2.card + S_t4.card) := by
      have h1 : S_pairs.card = S_gaps.card + (S_pairs \ S_gaps).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
      have h2 : (S_pairs \ S_gaps).card ≤ (S_t2 ∪ S_t4).card := Finset.card_le_card hdiff_sub
      have h3 : (S_t2 ∪ S_t4).card ≤ S_t2.card + S_t4.card := Finset.card_union_le S_t2 S_t4
      omega
    have hcu : (S_gaps.card : ℝ) ≤ (S_pairs.card : ℝ) := by exact_mod_cast hcard_upper
    have hcl : (S_pairs.card : ℝ) ≤ (S_gaps.card : ℝ) + ((S_t2.card : ℝ) + (S_t4.card : ℝ)) := by
      exact_mod_cast hcard_lower
    have heq_p : OMA.S_mo_217526.pairs 6 X = (S_pairs.card : ℝ) := by
      unfold OMA.S_mo_217526.pairs OMA.S_mo_217526.cnt
      dsimp only [S_pairs]
      apply congr_arg (Nat.cast : ℕ → ℝ); apply congr_arg Finset.card; ext p; simp
    have heq_g : OMA.S_mo_217526.gaps 6 X = (S_gaps.card : ℝ) := by
      unfold OMA.S_mo_217526.gaps OMA.S_mo_217526.cnt
      dsimp only [S_gaps]
    have heq_t2 : T2 X = (S_t2.card : ℝ) := rfl
    have heq_t4 : T4 X = (S_t4.card : ℝ) := rfl
    rw [heq_p, heq_g, heq_t2, heq_t4]
    exact ⟨by linarith, hcu⟩
  have hT2_zero : Tendsto (fun X => T2 X / OMA.S_mo_217526.scale X) atTop (𝓝 0) :=
    OMA.S_mo_217526_Proof.triples_div_scale_tendsto_zero 2 (Or.inl rfl)
  have hT4_zero : Tendsto (fun X => T4 X / OMA.S_mo_217526.scale X) atTop (𝓝 0) :=
    OMA.S_mo_217526_Proof.triples_div_scale_tendsto_zero 4 (Or.inr rfl)
  have hlower_tendsto : Tendsto (fun X => (OMA.S_mo_217526.pairs 6 X - (T2 X + T4 X)) / OMA.S_mo_217526.scale X)
      atTop (𝓝 (2 * A)) := by
    have hsum : Tendsto (fun X => OMA.S_mo_217526.pairs 6 X / OMA.S_mo_217526.scale X -
        (T2 X / OMA.S_mo_217526.scale X + T4 X / OMA.S_mo_217526.scale X)) atTop (𝓝 (2 * A - (0 + 0))) :=
      h6.sub (hT2_zero.add hT4_zero)
    rw [add_zero, sub_zero] at hsum
    refine hsum.congr (fun X => ?_)
    ring
  have hgaps6_tendsto : Tendsto (fun X => OMA.S_mo_217526.gaps 6 X / OMA.S_mo_217526.scale X) atTop (𝓝 (2 * A)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto h6
    · filter_upwards [hgaps6_bounds, Filter.eventually_ge_atTop 2] with X hXb hX2
      have hscale_pos : 0 < OMA.S_mo_217526.scale X := by
        unfold OMA.S_mo_217526.scale
        have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
        positivity
      exact div_le_div_of_nonneg_right hXb.1 (le_of_lt hscale_pos)
    · filter_upwards [hgaps6_bounds, Filter.eventually_ge_atTop 2] with X hXb hX2
      have hscale_pos : 0 < OMA.S_mo_217526.scale X := by
        unfold OMA.S_mo_217526.scale
        have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
        positivity
      exact div_le_div_of_nonneg_right hXb.2 (le_of_lt hscale_pos)
  have hdiv : Tendsto (fun X => (OMA.S_mo_217526.gaps 6 X / OMA.S_mo_217526.scale X) /
      (OMA.S_mo_217526.gaps 2 X / OMA.S_mo_217526.scale X)) atTop (𝓝 ((2 * A) / A)) :=
    hgaps6_tendsto.div hgaps2_tendsto (ne_of_gt hA)
  have h2A : (2 * A) / A = 2 := by
    have hAne : A ≠ 0 := ne_of_gt hA
    field_simp
  rw [h2A] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with X hX2
  have hscale_ne : OMA.S_mo_217526.scale X ≠ 0 := by
    unfold OMA.S_mo_217526.scale
    have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    positivity
  exact div_div_div_cancel_right₀ hscale_ne _ _

