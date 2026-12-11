import OMAReductions.R_oeis_a360589_R1_H2_R1

namespace A360589H1

private lemma prod_linear (P : Finset ℕ) (z : ℕ → ℕ) :
    2 ^ P.card * (2 + P.sum z) ≤ 2 * P.prod (fun r => 2 + z r) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.prod_insert ha, pow_succ]
    have h0 : 2 ^ P.card ≤ P.prod (fun r => 2 + z r) := by
      calc 2 ^ P.card = P.prod (fun _ => 2) := by simp
        _ ≤ P.prod (fun r => 2 + z r) := Finset.prod_le_prod' (fun r _ => by omega)
    nlinarith [Nat.mul_le_mul_right (z a) h0]

private lemma dyadic_div_bound {S q B : ℕ} (hS : 0 < S)
    (hm : ∀ r ∈ S.primeFactors, r ≤ q) (hk : 0 < S.primeFactors.card)
    (hbase : (4 * ∏ r ∈ S.primeFactors, r) ^ B ≤ 2 ^ (2 ^ S.primeFactors.card))
    (hslope : q ^ B ≤ 2 ^ (2 ^ (S.primeFactors.card - 1))) :
    B * (Nat.log 2 S + 2) ≤ S.divisors.card := by
  let k := S.primeFactors.card
  let z : ℕ → ℕ := fun r => S.factorization r - 1
  let Z := S.primeFactors.sum z
  let R := ∏ r ∈ S.primeFactors, r
  have hz_eq : ∀ r ∈ S.primeFactors, S.factorization r = z r + 1 := by
    intro r hr
    have hne : S.factorization r ≠ 0 :=
      Finsupp.mem_support_iff.mp (show r ∈ S.factorization.support from hr)
    dsimp [z]; omega
  have hS_le : S ≤ R * q ^ Z := by
    calc S = S.primeFactors.prod (fun r => r ^ S.factorization r) :=
          (Nat.prod_factorization_pow_eq_self hS.ne').symm
      _ ≤ S.primeFactors.prod (fun r => r * q ^ z r) := by
          apply Finset.prod_le_prod'
          intro r hr
          rw [hz_eq r hr, pow_succ, mul_comm]
          exact Nat.mul_le_mul_left r (Nat.pow_le_pow_left (hm r hr) _)
      _ = R * q ^ Z := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd_ge : 2 ^ k * (2 + Z) ≤ 2 * S.divisors.card := by
    rw [Nat.card_divisors hS.ne']
    have he : S.primeFactors.prod (fun r => S.factorization r + 1) =
        S.primeFactors.prod (fun r => 2 + z r) := by
      apply Finset.prod_congr rfl
      intro r hr; rw [hz_eq r hr]; omega
    rw [he]
    exact prod_linear S.primeFactors z
  have hx : 2 ^ (B * (Nat.log 2 S + 2)) ≤ 2 ^ (2 ^ k + 2 ^ (k - 1) * Z) := by
    calc 2 ^ (B * (Nat.log 2 S + 2))
        = (4 * 2 ^ Nat.log 2 S) ^ B := by rw [mul_comm B, pow_mul, pow_add]; ring
      _ ≤ (4 * (R * q ^ Z)) ^ B :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ((Nat.pow_log_le_self _ hS.ne').trans hS_le)) _
      _ = (4 * R) ^ B * (q ^ B) ^ Z := by
          rw [← mul_assoc, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm Z B]
      _ ≤ 2 ^ (2 ^ k) * (2 ^ (2 ^ (k - 1))) ^ Z :=
          Nat.mul_le_mul hbase (Nat.pow_le_pow_left hslope _)
      _ = 2 ^ (2 ^ k + 2 ^ (k - 1) * Z) := by rw [pow_add, pow_mul]
  have he : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have eq : k = (k - 1) + 1 := by dsimp [k]; omega
    nth_rw 1 [eq]; rw [pow_succ, mul_comm]
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx
  nlinarith [he, congrArg (fun x : ℕ => x * Z) he]

private lemma divisors_card_le_two_mul_sqrt {m : ℕ} (hm : 0 < m) :
    m.divisors.card ≤ 2 * Nat.sqrt m := by
  let s := Nat.sqrt m
  let D1 := m.divisors.filter (fun d => d ≤ s)
  let D2 := m.divisors.filter (fun d => ¬ d ≤ s)
  have hpart : D1.card + D2.card = m.divisors.card := Finset.card_filter_add_card_filter_not _
  have hD1 : D1.card ≤ s := by
    have hsub : D1 ⊆ Finset.Icc 1 s := by
      intro d hd
      obtain ⟨hdm, hds⟩ := Finset.mem_filter.mp hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdm) hm
      exact Finset.mem_Icc.mpr ⟨hpos, hds⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hD2 : D2.card ≤ D1.card := by
    refine Finset.card_le_card_of_injOn (fun d => m / d) ?_ ?_
    · intro d hd
      obtain ⟨hdm, hngt⟩ := Finset.mem_filter.mp hd
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hdm
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hq_dvd : m / d ∣ m := ⟨d, by rw [mul_comm, hmul]⟩
      have hq_le : m / d ≤ s := by
        have hlt : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
        have hds : s + 1 ≤ d := by omega
        by_contra hbig
        have hqs : s + 1 ≤ m / d := by omega
        have := Nat.mul_le_mul hds hqs
        omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq_dvd, hm.ne'⟩, hq_le⟩
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      have h1 : d1 * (m / d1) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1)
      have h2 : d2 * (m / d2) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1)
      have hq_pos : 0 < m / d1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
  omega

private lemma divisors_card_dyadic {m a S : ℕ} (hm : 0 < m) (hS : 0 < S)
    (hT_lt : m * 2 ^ a < 2 * S) :
    (m * 2 ^ a).divisors.card ≤ (ordCompl[2] m).divisors.card * (Nat.log 2 S + 2) := by
  let v := m.factorization 2
  let u := ordCompl[2] m
  have hu_pos : 0 < u := Nat.ordCompl_pos 2 hm.ne'
  have hm_eq : 2 ^ v * u = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hT_eq : m * 2 ^ a = 2 ^ (a + v) * u := by
    rw [← hm_eq, pow_add]; ring
  have hnd2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have hcop : (2 ^ (a + v)).Coprime u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).pow_left (a + v)
  have h2pow_div : (2 ^ (a + v)).divisors.card = a + v + 1 := by
    rw [Nat.card_divisors (pow_ne_zero (a + v) (by decide : (2 : ℕ) ≠ 0))]
    rcases Nat.eq_zero_or_pos (a + v) with h0 | hpos
    · simp [h0]
    · rw [Nat.primeFactors_pow 2 hpos.ne', Nat.prime_two.primeFactors, Finset.prod_singleton,
        Nat.prime_two.factorization_pow]
      simp
  have hdiv_T : (m * 2 ^ a).divisors.card = (a + v + 1) * u.divisors.card := by
    rw [hT_eq, hcop.card_divisors_mul, h2pow_div]
  have hpow_lt : 2 ^ (a + v) < 2 ^ (Nat.log 2 S + 2) := by
    have h1 : 2 ^ (a + v) ≤ m * 2 ^ a := by
      rw [hT_eq]
      exact Nat.le_mul_of_pos_right _ hu_pos
    have h2 : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
    have h3 : 2 * S < 2 ^ (Nat.log 2 S + 2) := by rw [pow_succ']; omega
    omega
  have hav_lt : a + v < Nat.log 2 S + 2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  rw [hdiv_T, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

private lemma primes_lt_count_bertrand :
    ∀ k : ℕ, 9 ≤ k → k ≤ ((Finset.range (2 ^ (k - 4))).filter Nat.Prime).card := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have hsub : k + 1 - 4 = (k - 4) + 1 := by omega
    rw [hsub, pow_succ']
    set N := 2 ^ (k - 4)
    have hN_ge : 32 ≤ N := by
      have : 2 ^ 5 ≤ 2 ^ (k - 4) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    obtain ⟨r, hrp, hr_gt, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
    have hr_ne : r ≠ 2 * N := by
      intro heq
      have h2r : 2 ∣ r := heq ▸ dvd_mul_right 2 N
      have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp).mp h2r |>.symm
      omega
    have hr_lt : r < 2 * N := lt_of_le_of_ne hr_le hr_ne
    have hins : insert r ((Finset.range N).filter Nat.Prime) ⊆
        (Finset.range (2 * N)).filter Nat.Prime := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hrp⟩
      · obtain ⟨hxr, hxp⟩ := Finset.mem_filter.mp hx'
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hxr; omega), hxp⟩
    have hr_not : r ∉ (Finset.range N).filter Nat.Prime := by
      intro hmem
      have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      omega
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hr_not] at hcard
    omega

private lemma exp_poly_bound_two_step :
    ∀ k : ℕ, 16 ≤ k → (2 + 2 * k * (k - 4)) * 2 ^ ((k - 1) / 2) ≤ 2 ^ k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h16 : k = 16
    · subst h16; decide
    by_cases h17 : k = 17
    · subst h17; decide
    have hk18 : 18 ≤ k := by omega
    have hprev := ih (k - 2) (by omega) (by omega)
    have hdiv : (k - 1) / 2 = (k - 2 - 1) / 2 + 1 := by omega
    have hpow_k : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have : k = (k - 2) + 2 := by omega
      nth_rw 1 [this]; rw [pow_add]; ring
    have hpow_h : 2 ^ ((k - 1) / 2) = 2 * 2 ^ ((k - 2 - 1) / 2) := by
      rw [hdiv, pow_succ']
    have hpoly : 2 + 2 * k * (k - 4) ≤ 2 * (2 + 2 * (k - 2) * (k - 2 - 4)) := by
      have ha : k - 4 = (k - 6) + 2 := by omega
      have hb : k - 2 - 4 = k - 6 := by omega
      have hc : k = (k - 6) + 6 := by omega
      have hd : k - 2 = (k - 6) + 4 := by omega
      set t := k - 6
      have ht : 12 ≤ t := by omega
      rw [ha, hb, hd, hc]
      nlinarith
    rw [hpow_k, hpow_h]
    calc (2 + 2 * k * (k - 4)) * (2 * 2 ^ ((k - 2 - 1) / 2))
        ≤ (2 * (2 + 2 * (k - 2) * (k - 2 - 4))) * (2 * 2 ^ ((k - 2 - 1) / 2)) :=
          Nat.mul_le_mul_right _ hpoly
      _ = 4 * ((2 + 2 * (k - 2) * (k - 2 - 4)) * 2 ^ ((k - 2 - 1) / 2)) := by ring
      _ ≤ 4 * 2 ^ (k - 2) := Nat.mul_le_mul_left 4 hprev

private lemma odd_divisors_le_4 : ∀ u : ℕ, u ≤ 23 → u % 2 = 1 → u.divisors.card ≤ 4 := by
  decide +kernel

private lemma odd_divisors_le_6 : ∀ u : ℕ, u ≤ 47 → u % 2 = 1 → u.divisors.card ≤ 6 := by
  decide +kernel

private lemma count_primes_24 : 9 ≤ ((Finset.range 24).filter Nat.Prime).card := by
  decide +kernel

private lemma count_primes_48 : 15 ≤ ((Finset.range 48).filter Nat.Prime).card := by
  decide +kernel

private lemma case_ge_16 {S q u k : ℕ} (hS : 0 < S) (hu_pos : 0 < u)
    (hk_eq : S.primeFactors.card = k) (hk16 : 16 ≤ k)
    (hS_max : ∀ r ∈ S.primeFactors, r ≤ q) (hR_le : ∏ r ∈ S.primeFactors, r ≤ q ^ k)
    (hu_lt : u < 2 ^ (k - 4)) (hq_le : q ≤ 2 ^ (2 * (k - 4))) :
    u.divisors.card * (Nat.log 2 S + 2) ≤ S.divisors.card := by
  let B := 2 ^ ((k - 1) / 2)
  have hu_div : u.divisors.card ≤ B := by
    have h1 := divisors_card_le_two_mul_sqrt hu_pos
    have hsq : Nat.sqrt u * Nat.sqrt u ≤ u := Nat.sqrt_le u
    have h4u : (2 * Nat.sqrt u) ^ 2 ≤ 4 * u := by nlinarith
    have h4p : 4 * u < 2 ^ (k - 2) := by
      have hpow : 2 ^ (k - 2) = 4 * 2 ^ (k - 4) := by
        have : k - 2 = (k - 4) + 2 := by omega
        rw [this, pow_add]; ring
      omega
    have hB2 : 2 ^ (k - 2) ≤ B ^ 2 := by
      dsimp [B]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (2 * Nat.sqrt u) ^ 2 < B ^ 2 := by omega
    have h3 : 2 * Nat.sqrt u < B := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le B) h2
    omega
  have hexp := exp_poly_bound_two_step k hk16
  have hbase : (4 * ∏ r ∈ S.primeFactors, r) ^ B ≤ 2 ^ (2 ^ S.primeFactors.card) := by
    rw [hk_eq]
    have h1 : 4 * ∏ r ∈ S.primeFactors, r ≤ 2 ^ (2 + 2 * k * (k - 4)) := by
      have hR2 : ∏ r ∈ S.primeFactors, r ≤ 2 ^ (2 * k * (k - 4)) := by
        calc ∏ r ∈ S.primeFactors, r ≤ q ^ k := hR_le
          _ ≤ (2 ^ (2 * (k - 4))) ^ k := Nat.pow_le_pow_left hq_le k
          _ = 2 ^ (2 * k * (k - 4)) := by rw [← pow_mul]; congr 1; ring
      rw [pow_add]
      exact Nat.mul_le_mul_left 4 hR2
    calc (4 * ∏ r ∈ S.primeFactors, r) ^ B
        ≤ (2 ^ (2 + 2 * k * (k - 4))) ^ B := Nat.pow_le_pow_left h1 B
      _ = 2 ^ ((2 + 2 * k * (k - 4)) * B) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) hexp
  have hslope : q ^ B ≤ 2 ^ (2 ^ (S.primeFactors.card - 1)) := by
    rw [hk_eq]
    have h1 : 2 * (k - 4) * B ≤ 2 ^ (k - 1) := by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        nth_rw 1 [this]; rw [pow_succ']
      have hcmp : 2 * (2 * (k - 4)) ≤ 2 + 2 * k * (k - 4) := by nlinarith
      have hmul : 2 * (2 * (k - 4) * B) ≤ 2 * 2 ^ (k - 1) := by
        calc 2 * (2 * (k - 4) * B) = (2 * (2 * (k - 4))) * B := by ring
          _ ≤ (2 + 2 * k * (k - 4)) * B := Nat.mul_le_mul_right B hcmp
          _ ≤ 2 ^ k := hexp
          _ = 2 * 2 ^ (k - 1) := h2k
      omega
    calc q ^ B ≤ (2 ^ (2 * (k - 4))) ^ B := Nat.pow_le_pow_left hq_le B
      _ = 2 ^ (2 * (k - 4) * B) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ (k - 1)) := Nat.pow_le_pow_right (by decide) h1
  have hdb := dyadic_div_bound (B := B) hS hS_max (by omega) hbase hslope
  exact (Nat.mul_le_mul_right _ hu_div).trans hdb

theorem solve_H1 : OMA.R_oeis_a360589_R1_H2_R1.H1 := by
  intro A p q S hp hq hA hpA hqA hpq hqp2 h2 hlow hhi hS heS hA8
  have hp_ne2 : p ≠ 2 := fun h => hpA (h ▸ h2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp_ne2; omega
  have hq_odd : q % 2 = 1 := by
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega); omega
  have hpq2 : p + 2 ≤ q := by omega
  have hq_le_S : q ≤ S := Nat.le_of_dvd hS (Nat.dvd_of_mem_primeFactors (by rw [heS]; simp))
  have hex_a : ∃ a : ℕ, S ≤ p * 2 ^ a := by
    refine ⟨S, ?_⟩
    have := Nat.lt_two_pow_self (n := S)
    nlinarith
  let a := Nat.find hex_a
  have ha_spec : S ≤ p * 2 ^ a := Nat.find_spec hex_a
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero, mul_one] at ha_spec
    omega
  have ha_prev : p * 2 ^ (a - 1) < S :=
    lt_of_not_ge (Nat.find_min hex_a (show a - 1 < a by omega))
  have hp2a_lt : p * 2 ^ a < 2 * S := by
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      have : a = (a - 1) + 1 := by omega
      nth_rw 1 [this]; rw [pow_succ']
    rw [hpow]; linarith
  have h2a_lt_S : 2 ^ a < S := by nlinarith
  let m := (S + 2 ^ a - 1) / 2 ^ a
  let T := m * 2 ^ a
  have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
  have hS_le_T : S ≤ T := by
    have hdm := Nat.div_add_mod (S + 2 ^ a - 1) (2 ^ a)
    have hml := Nat.mod_lt (S + 2 ^ a - 1) h2a_pos
    change S ≤ ((S + 2 ^ a - 1) / 2 ^ a) * 2 ^ a
    rw [mul_comm]
    omega
  have hT_lt_add : T < S + 2 ^ a := by
    have hdm := Nat.div_add_mod (S + 2 ^ a - 1) (2 ^ a)
    change ((S + 2 ^ a - 1) / 2 ^ a) * 2 ^ a < S + 2 ^ a
    rw [mul_comm]
    omega
  have hT_lt_2S : T < 2 * S := by omega
  have hpT_lt : p * T < q * S := by
    have h1 : p * T < p * (S + 2 ^ a) := Nat.mul_lt_mul_of_pos_left hT_lt_add hp.pos
    have h2' : p * (S + 2 ^ a) = p * S + p * 2 ^ a := by ring
    have h3 : (p + 2) * S ≤ q * S := Nat.mul_le_mul_right S hpq2
    nlinarith
  have hm_pos : 0 < m := by
    change 0 < (S + 2 ^ a - 1) / 2 ^ a
    exact Nat.div_pos (by omega) h2a_pos
  have hm_le_p : m ≤ p := by
    change (S + 2 ^ a - 1) / 2 ^ a ≤ p
    have hmul_eq : (p + 1) * 2 ^ a = p * 2 ^ a + 2 ^ a := by ring
    have hlt : S + 2 ^ a - 1 < (p + 1) * 2 ^ a := by omega
    have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
    omega
  have hT_pf : T.primeFactors ⊆ insert p A := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    rw [show T = m * 2 ^ a from rfl, Nat.primeFactors_mul hm_pos.ne' h2a_pos.ne'] at hr
    rcases Finset.mem_union.mp hr with hrm | hr2
    · have hr_le : r ≤ m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hrm)
      by_cases hrp_eq : r = p
      · exact Finset.mem_insert.mpr (Or.inl hrp_eq)
      · exact Finset.mem_insert.mpr (Or.inr (hlow r hrp (by omega)))
    · have hr_dvd : r ∣ 2 ^ a := Nat.dvd_of_mem_primeFactors hr2
      have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow hr_dvd)
      exact Finset.mem_insert.mpr (Or.inr (hr_eq2 ▸ h2))
  -- Now bound T.divisors.card ≤ S.divisors.card using dyadic_div_bound!
  refine ⟨T, hS_le_T, hpT_lt, hT_pf, ?_⟩
  let u := ordCompl[2] m
  have hu_pos : 0 < u := Nat.ordCompl_pos 2 hm_pos.ne'
  have hu_le_p : u ≤ p := (Nat.le_of_dvd hm_pos (Nat.ordCompl_dvd m 2)).trans hm_le_p
  have hu_odd : u % 2 = 1 := by
    have hnd := Nat.not_dvd_ordCompl Nat.prime_two hm_pos.ne'
    omega
  have hT_div : T.divisors.card ≤ u.divisors.card * (Nat.log 2 S + 2) :=
    divisors_card_dyadic hm_pos hS hT_lt_2S
  let k := S.primeFactors.card
  have hk_eq : k = A.card + 1 := by
    dsimp [k]; rw [heS, Finset.card_insert_of_notMem hqA]
  have hk9 : 9 ≤ k := by omega
  have hS_max : ∀ r ∈ S.primeFactors, r ≤ q := by
    intro r hr
    rw [heS] at hr
    rcases Finset.mem_insert.mp hr with rfl | hrA
    · exact le_rfl
    · exact (hhi r hrA).le
  have hR_le : ∏ r ∈ S.primeFactors, r ≤ q ^ k := by
    calc ∏ r ∈ S.primeFactors, r ≤ ∏ _ ∈ S.primeFactors, q :=
          Finset.prod_le_prod' fun r hr => hS_max r hr
      _ = q ^ k := by simp [k]
  have hprime_upper : ∀ N : ℕ, k ≤ ((Finset.range N).filter Nat.Prime).card → p < N := by
    intro N hN
    by_contra hge
    have hsub : (Finset.range N).filter Nat.Prime ⊆ A := by
      intro r hr
      obtain ⟨hrr, hrp⟩ := Finset.mem_filter.mp hr
      exact hlow r hrp (by rw [Finset.mem_range] at hrr; omega)
    have hle : k ≤ A.card := hN.trans (Finset.card_le_card hsub)
    rw [hk_eq] at hle
    exact Nat.not_succ_le_self A.card hle
  by_cases hk_eq9 : k = 9
  · have hp23 : p ≤ 23 := by
      have : p < 24 := hprime_upper 24 (hk_eq9.symm ▸ count_primes_24)
      omega
    have hq528 : q ≤ 528 := by nlinarith
    have hu_div : u.divisors.card ≤ 4 := odd_divisors_le_4 u (by omega) hu_odd
    have hbase : (4 * ∏ r ∈ S.primeFactors, r) ^ 4 ≤ 2 ^ (2 ^ k) := by
      have hq2 : q ≤ 2 ^ 10 := hq528.trans (by decide)
      have h1 : 4 * ∏ r ∈ S.primeFactors, r ≤ 2 ^ 92 := by
        rw [hk_eq9] at hR_le
        calc 4 * ∏ r ∈ S.primeFactors, r ≤ 2 ^ 2 * (2 ^ 10) ^ 9 :=
              Nat.mul_le_mul_left 4 (hR_le.trans (Nat.pow_le_pow_left hq2 9))
          _ = 2 ^ 92 := by rw [← pow_mul, ← pow_add]
      calc (4 * ∏ r ∈ S.primeFactors, r) ^ 4 ≤ (2 ^ 92) ^ 4 := Nat.pow_le_pow_left h1 4
        _ = 2 ^ (92 * 4) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 ^ 9) := Nat.pow_le_pow_right (by decide) (by decide)
        _ = 2 ^ (2 ^ k) := by rw [hk_eq9]
    have hslope : q ^ 4 ≤ 2 ^ (2 ^ (k - 1)) := by
      have hq2 : q ≤ 2 ^ 10 := hq528.trans (by decide)
      calc q ^ 4 ≤ (2 ^ 10) ^ 4 := Nat.pow_le_pow_left hq2 4
        _ = 2 ^ (10 * 4) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 ^ 8) := Nat.pow_le_pow_right (by decide) (by decide)
        _ = 2 ^ (2 ^ (k - 1)) := by rw [hk_eq9]
    have hdb := dyadic_div_bound (B := 4) hS hS_max (by omega) hbase hslope
    exact hT_div.trans ((Nat.mul_le_mul_right _ hu_div).trans hdb)
  · by_cases hk_le15 : k ≤ 15
    · have hp47 : p ≤ 47 := by
        have : p < 48 := hprime_upper 48 (hk_le15.trans count_primes_48)
        omega
      have hq2208 : q ≤ 2208 := by nlinarith
      have hu_div : u.divisors.card ≤ 6 := odd_divisors_le_6 u (by omega) hu_odd
      have hbase : (4 * ∏ r ∈ S.primeFactors, r) ^ 6 ≤ 2 ^ (2 ^ k) := by
        have hq2 : q ≤ 2 ^ 12 := hq2208.trans (by decide)
        have h1 : 4 * ∏ r ∈ S.primeFactors, r ≤ 2 ^ (2 + 12 * k) := by
          have hR2 : ∏ r ∈ S.primeFactors, r ≤ 2 ^ (12 * k) := by
            calc ∏ r ∈ S.primeFactors, r ≤ q ^ k := hR_le
              _ ≤ (2 ^ 12) ^ k := Nat.pow_le_pow_left hq2 k
              _ = 2 ^ (12 * k) := by rw [← pow_mul]
          rw [pow_add]
          exact Nat.mul_le_mul_left 4 hR2
        have hexp_small : (2 + 12 * k) * 6 ≤ 2 ^ k := by
          have hk10 : 10 ≤ k := by omega
          interval_cases k <;> decide
        calc (4 * ∏ r ∈ S.primeFactors, r) ^ 6
            ≤ (2 ^ (2 + 12 * k)) ^ 6 := Nat.pow_le_pow_left h1 6
          _ = 2 ^ ((2 + 12 * k) * 6) := by rw [← pow_mul]
          _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) hexp_small
      have hslope : q ^ 6 ≤ 2 ^ (2 ^ (k - 1)) := by
        have hq2 : q ≤ 2 ^ 12 := hq2208.trans (by decide)
        have hpow : 72 ≤ 2 ^ (k - 1) := by
          have hk10 : 10 ≤ k := by omega
          have : 2 ^ 9 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        calc q ^ 6 ≤ (2 ^ 12) ^ 6 := Nat.pow_le_pow_left hq2 6
          _ = 2 ^ (12 * 6) := by rw [← pow_mul]
          _ ≤ 2 ^ (2 ^ (k - 1)) := Nat.pow_le_pow_right (by decide) hpow
      have hdb := dyadic_div_bound (B := 6) hS hS_max (by omega) hbase hslope
      exact hT_div.trans ((Nat.mul_le_mul_right _ hu_div).trans hdb)
    · have hk16 : 16 ≤ k := by omega
      have hp_lt : p < 2 ^ (k - 4) := hprime_upper (2 ^ (k - 4)) (primes_lt_count_bertrand k hk9)
      have hq_le : q ≤ 2 ^ (2 * (k - 4)) := by
        have h1 : p ^ 2 ≤ (2 ^ (k - 4)) ^ 2 := Nat.pow_le_pow_left hp_lt.le 2
        rw [← pow_mul, mul_comm (k - 4) 2] at h1
        omega
      exact hT_div.trans (case_ge_16 hS hu_pos rfl hk16 hS_max hR_le (lt_of_le_of_lt hu_le_p hp_lt) hq_le)

end A360589H1

theorem OMA.solution : OMA.R_oeis_a360589_R1_H2_R1.H1 := A360589H1.solve_H1
