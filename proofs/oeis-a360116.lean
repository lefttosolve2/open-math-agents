import OMAStatements.S_oeis_a360116
import Mathlib

namespace OMA.A360116Proof

open OMA.S_oeis_a360116

private lemma three_le_a333570_of_prod {n q m : ℕ} (hn : n = q * m) (h2 : 2 ≤ n)
    (hcop : q.Coprime m) (a₁ a₂ a₃ : ZMod q × ZMod m)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (ha₁ : a₁ ^ n + a₁ = 0) (ha₂ : a₂ ^ n + a₂ = 0) (ha₃ : a₃ ^ n + a₃ = 0) :
    3 ≤ a333570 n := by
  subst hn
  have : NeZero (q * m) := ⟨by omega⟩
  let e : ZMod q × ZMod m ≃+* ZMod (q * m) := (ZMod.chineseRemainder hcop).symm
  let x₁ := e a₁
  let x₂ := e a₂
  let x₃ := e a₃
  have hx12 : x₁.val ≠ x₂.val := fun h => h12 (e.injective (ZMod.val_injective (q * m) h))
  have hx13 : x₁.val ≠ x₃.val := fun h => h13 (e.injective (ZMod.val_injective (q * m) h))
  have hx23 : x₂.val ≠ x₃.val := fun h => h23 (e.injective (ZMod.val_injective (q * m) h))
  have hmem : ∀ a : ZMod q × ZMod m, a ^ (q * m) + a = 0 →
      (e a).val ∈ (Finset.range (q * m)).filter (fun c => q * m ∣ c ^ (q * m) + c) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt (e a), ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ← map_pow, ← map_add, ha, map_zero]
  have hsub : ({x₁.val, x₂.val, x₃.val} : Finset ℕ) ⊆
      (Finset.range (q * m)).filter (fun c => q * m ∣ c ^ (q * m) + c) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hmem a₁ ha₁
    · exact hmem a₂ ha₂
    · exact hmem a₃ ha₃
  have hcard : ({x₁.val, x₂.val, x₃.val} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hx23]
    · simp [hx12, hx13]
  unfold a333570
  exact hcard ▸ Finset.card_le_card hsub

private lemma forward_even {n : ℕ} (h2 : 2 ≤ n) (heven : Even n)
    (h : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) :
    a333570 n ≤ 2 := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have hodd_n1 : Odd (n - 1) := by
    obtain ⟨t, ht⟩ := heven
    exact ⟨t - 1, by omega⟩
  have hndvd2 : ¬ (2 ∣ n - 1) := by
    obtain ⟨t, ht⟩ := hodd_n1
    omega
  have hv0 : padicValNat 2 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd hndvd2
  have hpf : n.primeFactors = {2} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hn0⟩, ?_⟩
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hple : padicValNat 2 (p - 1) ≤ 0 := hv0 ▸ h p hp_mem
    by_contra hp2
    have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    have h2dvd : 2 ∣ p - 1 := by omega
    have hge1 : 1 ≤ padicValNat 2 (p - 1) := one_le_padicValNat_of_dvd (by omega) h2dvd
    omega
  set k := n.factorization 2
  have hn_eq : n = 2 ^ k := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hn_eq
    omega
  have hsub : (Finset.range n).filter (fun c => n ∣ c ^ n + c) ⊆ {0, n - 1} := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨hc_lt, hdvd⟩ := hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      have hfac : c ^ n + c = c * (c ^ (n - 1) + 1) := by
        have hpow : c ^ n = c * c ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [hpow, mul_add, mul_one]
      rw [hfac] at hdvd
      have h2nc : ¬ (2 ∣ c) := by
        intro h2c
        have h2pow : 2 ∣ c ^ (n - 1) := dvd_pow h2c (by omega)
        have h2not : ¬ (2 ∣ c ^ (n - 1) + 1) := by omega
        have hcop : Nat.Coprime (2 ^ k) (c ^ (n - 1) + 1) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr h2not).pow_left k
        have hnc : n ∣ c := by
          rw [hn_eq]
          exact hcop.dvd_of_dvd_mul_right (hn_eq ▸ hdvd)
        have := Nat.le_of_dvd (by omega) hnc
        omega
      have hcop_cn : Nat.Coprime c n := by
        rw [hn_eq]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2nc).symm.pow_right k
      have hdvd_pow : n ∣ c ^ (n - 1) + 1 := hcop_cn.symm.dvd_of_dvd_mul_left hdvd
      let u : (ZMod n)ˣ := -(ZMod.unitOfCoprime c hcop_cn)
      have hu_val : (u : ZMod n) = -(c : ZMod n) := by
        simp [u]
      have hc_pow : (c : ZMod n) ^ (n - 1) = -1 := by
        have hz : ((c ^ (n - 1) + 1 : ℕ) : ZMod n) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_pow
        push_cast at hz
        exact eq_neg_of_add_eq_zero_left hz
      have hu_pow : u ^ (n - 1) = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, hu_val, neg_eq_neg_one_mul, mul_pow,
          hodd_n1.neg_one_pow, hc_pow]
        ring
      have hu_tot : u ^ (2 ^ (k - 1)) = 1 := by
        have hcard : Fintype.card (ZMod n)ˣ = 2 ^ (k - 1) := by
          rw [ZMod.card_units_eq_totient, hn_eq, Nat.totient_prime_pow Nat.prime_two (by omega)]
          simp
        rw [← hcard]
        exact pow_card_eq_one
      have hord1 : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
      have hord2 : orderOf u ∣ 2 ^ (k - 1) := orderOf_dvd_of_pow_eq_one hu_tot
      have hcop_exp : Nat.Coprime (n - 1) (2 ^ (k - 1)) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).symm.pow_right (k - 1)
      have hord_dvd1 : orderOf u ∣ 1 := by
        rw [← hcop_exp.gcd_eq_one]
        exact Nat.dvd_gcd hord1 hord2
      have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd1)
      have hcz : (c : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        have h1 : -(c : ZMod n) = 1 := by
          rw [← hu_val, hu1, Units.val_one]
        have h2z : (c : ZMod n) = -1 := by
          linear_combination -h1
        have hn1z : ((n - 1 : ℕ) : ZMod n) = -1 := by
          have : (((n - 1) + 1 : ℕ) : ZMod n) = 0 := by
            rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
          push_cast at this
          exact eq_neg_of_add_eq_zero_left this
        rw [h2z, hn1z]
      have hval := congrArg ZMod.val hcz
      rw [ZMod.val_natCast_of_lt hc_lt, ZMod.val_natCast_of_lt (by omega)] at hval
      exact hval
  unfold a333570
  exact le_trans (Finset.card_le_card hsub) (by
    exact le_trans (Finset.card_insert_le 0 {n - 1}) (by simp))

private lemma forward_odd {n : ℕ} (h2 : 2 ≤ n) (hodd : Odd n)
    (h : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) :
    a333570 n ≤ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hsub : (Finset.range n).filter (fun c => n ∣ c ^ n + c) ⊆ {0} := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range] at hc
    obtain ⟨hc_lt, hdvd⟩ := hc
    rw [Finset.mem_singleton]
    by_contra hc0
    have hfac : c ^ n + c = c * (c ^ (n - 1) + 1) := by
      have hpow : c ^ n = c * c ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow, mul_add, mul_one]
    rw [hfac] at hdvd
    have hnc : n ∣ c := by
      rw [← Nat.factorization_le_iff_dvd hn0 hc0]
      intro p
      by_cases hp_mem : p ∈ n.primeFactors
      · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
        have hp2 : p ≠ 2 := by
          intro hpeq
          subst hpeq
          obtain ⟨t, ht⟩ := hodd
          omega
        by_cases hpc : p ∣ c
        · have hp_pow : p ∣ c ^ (n - 1) := dvd_pow hpc hn1
          have hp_ndvd : ¬ (p ∣ c ^ (n - 1) + 1) := by
            intro h1
            have : p ∣ 1 := (Nat.dvd_add_right hp_pow).mp h1
            exact hp.not_dvd_one this
          have hcop : Nat.Coprime (p ^ n.factorization p) (c ^ (n - 1) + 1) :=
            (hp.coprime_iff_not_dvd.mpr hp_ndvd).pow_left _
          have hpe_dvd_n : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
          have hpe_dvd_c : p ^ n.factorization p ∣ c :=
            hcop.dvd_of_dvd_mul_right (dvd_trans hpe_dvd_n hdvd)
          exact (hp.pow_dvd_iff_le_factorization hc0).mp hpe_dvd_c
        · exfalso
          have hcop_cp : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hpc).symm
          have hp_dvd_pow : p ∣ c ^ (n - 1) + 1 :=
            hcop_cp.symm.dvd_of_dvd_mul_left (dvd_trans hp_dvd_n hdvd)
          have : Fact p.Prime := ⟨hp⟩
          let u : (ZMod p)ˣ := ZMod.unitOfCoprime c hcop_cp
          have hu_pow : u ^ (n - 1) = -1 := by
            apply Units.ext
            rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
            change (c : ZMod p) ^ (n - 1) = -1
            have hz : ((c ^ (n - 1) + 1 : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_pow
            push_cast at hz
            exact eq_neg_of_add_eq_zero_left hz
          have hneg1_ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
            intro heq
            have h1 := congrArg Units.val heq
            simp only [Units.val_neg, Units.val_one] at h1
            have h2z : ((2 : ℕ) : ZMod p) = 0 := by
              push_cast
              linear_combination -h1
            have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
            have := Nat.le_of_dvd (by omega) hp_dvd2
            have := hp.two_le
            omega
          have hu_pow_ne : u ^ (n - 1) ≠ 1 := hu_pow ▸ hneg1_ne
          have hu_2pow : u ^ (2 * (n - 1)) = 1 := by
            rw [mul_comm, pow_mul, hu_pow]
            simp
          set d := orderOf u
          have hd_dvd_2n1 : d ∣ 2 * (n - 1) := orderOf_dvd_of_pow_eq_one hu_2pow
          have hd_ndvd_n1 : ¬ (d ∣ n - 1) := fun h1 =>
            hu_pow_ne (orderOf_dvd_iff_pow_eq_one.mp h1)
          have hd_dvd_p1 : d ∣ p - 1 := by
            have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
              rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
            rw [← hcard]
            exact orderOf_dvd_card
          have hd0 : d ≠ 0 := by
            intro h0
            rw [h0] at hd_dvd_p1
            have := hp.two_le
            omega
          have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
          have hvd_le_vp : padicValNat 2 d ≤ padicValNat 2 (p - 1) := by
            have hle := (Nat.factorization_le_iff_dvd hd0 hp1_ne).mpr hd_dvd_p1 2
            rwa [Nat.factorization_def d Nat.prime_two,
              Nat.factorization_def (p - 1) Nat.prime_two] at hle
          have hvd_le_vn : padicValNat 2 d ≤ padicValNat 2 (n - 1) :=
            le_trans hvd_le_vp (h p hp_mem)
          apply hd_ndvd_n1
          rw [← Nat.factorization_le_iff_dvd hd0 hn1]
          intro q
          by_cases hq2 : q = 2
          · subst hq2
            rwa [Nat.factorization_def d Nat.prime_two,
              Nat.factorization_def (n - 1) Nat.prime_two]
          · have hle := (Nat.factorization_le_iff_dvd hd0 (by omega)).mpr hd_dvd_2n1 q
            rw [Nat.factorization_mul (by omega) hn1, Finsupp.add_apply,
              Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hq2,
              zero_add] at hle
            exact hle
      · have h0 : n.factorization p = 0 := by
          rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_mem
        rw [h0]
        exact Nat.zero_le _
    have := Nat.le_of_dvd (by omega) hnc
    omega
  unfold a333570
  exact le_trans (Finset.card_le_card hsub) (by simp)

private lemma backward {n : ℕ} (h2 : 2 ≤ n)
    (h : ¬ ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) :
    3 ≤ a333570 n := by
  push Not at h
  obtain ⟨p, hp_mem, hlt⟩ := h
  have hn0 : n ≠ 0 := by omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp2 : p ≠ 2 := by
    intro hpeq
    subst hpeq
    simp at hlt
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  set e := n.factorization p
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn0 hp_dvd
  set q := p ^ e
  have hq_dvd : q ∣ n := Nat.ordProj_dvd n p
  set m := n / q
  have hn_eq : n = q * m := (Nat.mul_div_cancel' hq_dvd).symm
  have hq_ge3 : 3 ≤ q := le_trans hp_ge3 (Nat.le_self_pow (by omega) p)
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn_eq
    omega
  have hpm : ¬ (p ∣ m) := by
    intro h1
    have hpe1 : p ^ (e + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      exact mul_dvd_mul_left q h1
    have := (hp.pow_dvd_iff_le_factorization hn0).mp hpe1
    omega
  have hcop : q.Coprime m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
  have : Fact (1 < q) := ⟨by omega⟩
  rcases Nat.even_or_odd n with heven | hodd
  · have h2ndvd_q : ¬ (2 ∣ q) := by
      intro h2q
      have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2q
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
      exact hp2 this.symm
    have h2m : 2 ∣ m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd_q).dvd_of_dvd_mul_left
        (hn_eq ▸ even_iff_two_dvd.mp heven)
    have hm_ge2 : 2 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h2m
    have : Fact (1 < m) := ⟨by omega⟩
    have hneg1_q : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hneg1_m : (-1 : ZMod m) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    apply three_le_a333570_of_prod hn_eq h2 hcop (0, 0) (0, -1) (-1, 0)
    · intro heq; exact hneg1_m (congrArg Prod.snd heq).symm
    · intro heq; exact hneg1_q (congrArg Prod.fst heq).symm
    · intro heq; exact hneg1_q (congrArg Prod.fst heq).symm
    · ext <;> simp [zero_pow hn0]
    · ext
      · simp [zero_pow hn0]
      · simp [heven.neg_one_pow]
    · ext
      · simp [heven.neg_one_pow]
      · simp [zero_pow hn0]
  · set k := padicValNat 2 (n - 1)
    have hn1 : n - 1 ≠ 0 := by omega
    have h2_dvd_n1 : 2 ∣ n - 1 := by
      obtain ⟨t, ht⟩ := hodd
      omega
    have hk_pos : 1 ≤ k := one_le_padicValNat_of_dvd hn1 h2_dvd_n1
    have h2k1_dvd_p1 : 2 ^ (k + 1) ∣ p - 1 := by
      rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega),
        Nat.factorization_def (p - 1) Nat.prime_two]
      omega
    set N := q.totient
    have hN_eq : N = p ^ (e - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
    have h2k1_dvd_N : 2 ^ (k + 1) ∣ N := hN_eq ▸ dvd_mul_of_dvd_right h2k1_dvd_p1 _
    obtain ⟨M, hM⟩ := h2k1_dvd_N
    have hN_pos : 0 < N := Nat.totient_pos.mpr (by omega)
    have hM_pos : 1 ≤ M := by
      by_contra h0
      have : M = 0 := by omega
      rw [this, mul_zero] at hM
      omega
    have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have hord : orderOf g = N := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient]
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg (-1))
    have hN_int_pos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN_pos
    set t' : ℕ := (z % (N : ℤ)).toNat
    have ht'_lt : t' < N := by
      have h1 : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (by omega)
      have h2' : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z hN_int_pos
      omega
    have hgt' : g ^ t' = -1 := by
      have ht'_cast : (t' : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
      rw [← zpow_natCast, ht'_cast, ← hord, zpow_mod_orderOf, hz]
    have hneg1_ne : (-1 : (ZMod q)ˣ) ≠ 1 := by
      intro heq
      have h1 := congrArg Units.val heq
      simp only [Units.val_neg, Units.val_one] at h1
      have h2z : ((2 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination -h1
      have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
      have := Nat.le_of_dvd (by omega) hq_dvd2
      omega
    have ht'_pos : 0 < t' := by
      by_contra h0
      have : t' = 0 := by omega
      rw [this, pow_zero] at hgt'
      exact hneg1_ne hgt'.symm
    have hN_dvd_2t' : N ∣ 2 * t' := by
      rw [← hord]
      apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm, pow_mul, hgt']
      simp
    have h2t'_eq_N : 2 * t' = N := by
      obtain ⟨s, hs⟩ := hN_dvd_2t'
      have hs1 : s = 1 := by
        rcases s with _ | _ | s
        · omega
        · rfl
        · nlinarith
      rw [hs1, mul_one] at hs
      exact hs
    have ht'_eq : t' = 2 ^ k * M := by
      have : 2 * t' = 2 * (2 ^ k * M) := by
        rw [h2t'_eq_N, hM, pow_succ']
        ring
      omega
    let h : (ZMod q)ˣ := g ^ M
    have hh_2k : h ^ (2 ^ k) = -1 := by
      dsimp only [h]
      rw [← pow_mul, mul_comm, ← ht'_eq, hgt']
    have h2k_dvd_n1 : 2 ^ k ∣ n - 1 := by
      rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn1,
        Nat.factorization_def (n - 1) Nat.prime_two]
    set r := (n - 1) / 2 ^ k
    have hn1_eq : n - 1 = 2 ^ k * r := (Nat.mul_div_cancel' h2k_dvd_n1).symm
    have hr_odd : Odd r := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2r
      have h2k1_n1 : 2 ^ (k + 1) ∣ n - 1 := by
        rw [hn1_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ k) h2r
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn1).mp h2k1_n1
      rw [Nat.factorization_def (n - 1) Nat.prime_two] at this
      omega
    have hh_n1 : h ^ (n - 1) = -1 := by
      rw [hn1_eq, pow_mul, hh_2k, hr_odd.neg_one_pow]
    have hhinv_n1 : h⁻¹ ^ (n - 1) = -1 := by
      rw [inv_pow, hh_n1, inv_neg, inv_one]
    have hh_ne_inv : h ≠ h⁻¹ := by
      intro heq
      have h2one : h ^ 2 = 1 := by
        rw [sq]
        conv_rhs => rw [← mul_inv_cancel h]
        rw [← heq]
      have hg2M : g ^ (2 * M) = 1 := by
        rw [mul_comm, pow_mul]
        exact h2one
      have hN_dvd_2M : N ∣ 2 * M := hord ▸ orderOf_dvd_of_pow_eq_one hg2M
      have h2k1_ge4 : 4 ≤ 2 ^ (k + 1) := by
        have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        norm_num at this
        exact this
      have hlt_N : 2 * M < N := by
        rw [hM]
        nlinarith
      have := Nat.le_of_dvd (by omega) hN_dvd_2M
      omega
    let u₁ : ZMod q := Units.val h
    let u₂ : ZMod q := Units.val h⁻¹
    have hu₁_ne0 : u₁ ≠ 0 := Units.ne_zero h
    have hu₂_ne0 : u₂ ≠ 0 := Units.ne_zero h⁻¹
    have hu₁_ne_u₂ : u₁ ≠ u₂ := fun heq => hh_ne_inv (Units.ext heq)
    have hu_eq : ∀ u : (ZMod q)ˣ, u ^ (n - 1) = -1 → (u : ZMod q) ^ n + (u : ZMod q) = 0 := by
      intro u hu
      have hpow : (u : ZMod q) ^ n = (u : ZMod q) * (u : ZMod q) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow, ← Units.val_pow_eq_pow_val, hu, Units.val_neg, Units.val_one]
      ring
    apply three_le_a333570_of_prod hn_eq h2 hcop (0, 0) (u₁, 0) (u₂, 0)
    · intro heq; exact hu₁_ne0 (congrArg Prod.fst heq).symm
    · intro heq; exact hu₂_ne0 (congrArg Prod.fst heq).symm
    · intro heq; exact hu₁_ne_u₂ (congrArg Prod.fst heq)
    · ext <;> simp [zero_pow hn0]
    · ext
      · simpa using hu_eq h hh_n1
      · simp [zero_pow hn0]
    · ext
      · simpa using hu_eq h⁻¹ hhinv_n1
      · simp [zero_pow hn0]

theorem main_proof : ∀ n : ℕ, 2 ≤ n → a n = if a333570 n ≤ 2 then 1 else 0 := by
  intro n h2
  unfold a
  have hiff :
      (∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)) ↔ a333570 n ≤ 2 := by
    constructor
    · intro h
      rcases Nat.even_or_odd n with heven | hodd
      · exact forward_even h2 heven h
      · exact forward_odd h2 hodd h
    · intro h
      by_contra hnot
      have h3 := backward h2 hnot
      omega
  by_cases hp : ∀ p ∈ n.primeFactors, padicValNat 2 (p - 1) ≤ padicValNat 2 (n - 1)
  · rw [if_pos hp, if_pos (hiff.mp hp)]
  · have hq : ¬ (a333570 n ≤ 2) := fun h => hp (hiff.mpr h)
    rw [if_neg hp, if_neg hq]

end OMA.A360116Proof

open OMA.A360116Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a360116.main :=
  main_proof
