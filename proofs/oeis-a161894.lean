import OMAStatements.S_oeis_a161894

namespace OMA.A161894Proof
open OMA.S_oeis_a161894 Nat

private abbrev tau (m : ℕ) := m.divisors.card
private noncomputable abbrev P := Nat.nth Nat.Prime
private theorem pmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem tau_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    tau (p ^ a) = a + 1 := by
  change (p ^ a).divisors.card = _
  rw [Nat.divisors_prime_pow hp]
  simp

private theorem tau_pair {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hrp : p.Coprime r) (hrq : q.Coprime r) (a b : ℕ) :
    tau (p ^ a * (q ^ b * r)) = (a + 1) * ((b + 1) * tau r) := by
  change (p ^ a * (q ^ b * r)).divisors.card = _
  rw [((Nat.coprime_pow_primes a b hp hq hne).mul_right (hrp.pow_left a)).card_divisors_mul,
    (hrq.pow_left b).card_divisors_mul]
  exact congrArg₂ (· * ·) (tau_pow hp a) (congrArg (· * tau r) (tau_pow hq b))

private theorem split_pair {m p q : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) :
    ∃ r : ℕ, 0 < r ∧ p.Coprime r ∧ q.Coprime r ∧
      p ^ m.factorization p * (q ^ m.factorization q * r) = m := by
  let s := m / p ^ m.factorization p
  have hs : 0 < s := Nat.ordCompl_pos p hm.ne'
  have hps : p.Coprime s := Nat.coprime_ordCompl hp hm.ne'
  let r := s / q ^ s.factorization q
  have hqr : q.Coprime r := Nat.coprime_ordCompl hq hs.ne'
  have hsr : q ^ s.factorization q * r = s := Nat.ordProj_mul_ordCompl_eq_self s q
  have hms : p ^ m.factorization p * s = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hqexp : m.factorization q = s.factorization q := by
    rw [← hms, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hs.ne',
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_of_ne hne.symm, zero_add]
  exact ⟨r, Nat.ordCompl_pos q hs.ne', hps.coprime_dvd_right ⟨_, by rw [← hsr, mul_comm]⟩,
    hqr, by rw [hqexp, hsr, hms]⟩

-- Changing two prime exponents leaves the other divisor-count factors intact.
private theorem exchange {m p q a b : ℕ} (hm : IsHighlyComposite m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hsize : p ^ a * q ^ b < p ^ m.factorization p * q ^ m.factorization q)
    (hcount : (m.factorization p + 1) * (m.factorization q + 1) ≤ (a + 1) * (b + 1)) :
    False := by
  obtain ⟨r, hr, hrp, hrq, he⟩ := split_pair hm.1 hp hq hne
  have hlt : p ^ a * (q ^ b * r) < m := by
    rw [← mul_assoc, ← he, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hsize hr
  have hc := hm.2 _ (Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos (pow_pos hq.pos _) hr)) hlt
  change tau (p ^ a * (q ^ b * r)) < tau m at hc
  rw [tau_pair hp hq hne hrp hrq, ← he, tau_pair hp hq hne hrp hrq,
    ← mul_assoc, ← mul_assoc] at hc
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right _ hcount)) hc

private theorem exponent_mono {m : ℕ} (hm : IsHighlyComposite m) :
    Antitone fun i => m.factorization (P i) := by
  intro i j hij
  by_contra! h
  have hij' : i < j := lt_of_le_of_ne hij (by rintro rfl; exact (lt_irrefl _) h)
  have hpq := pmono hij'
  have hp := Nat.prime_nth_prime i
  have hq := Nat.prime_nth_prime j
  let a := m.factorization (P i)
  let b := m.factorization (P j)
  change a < b at h
  apply exchange hm hp hq hpq.ne (a := b) (b := a)
  · change P i ^ b * P j ^ a < P i ^ a * P j ^ b
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.le
    have hd0 : d ≠ 0 := by omega
    rw [hd, pow_add, pow_add]
    calc
      _ = (P i ^ a * P j ^ a) * P i ^ d := by ac_rfl
      _ < (P i ^ a * P j ^ a) * P j ^ d :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq hd0) (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
      _ = _ := by ac_rfl
  · exact (mul_comm _ _).le

-- If the larger prime is absent, exchanging for one copy of it doubles its contribution.
private theorem absent_bound {m i j k : ℕ} (hm : IsHighlyComposite m) (hij : i < j)
    (hz : m.factorization (P j) = 0) (hs : P j < P i ^ k) :
    m.factorization (P i) + 1 < 2 * k := by
  by_contra! h
  have hk : k ≤ m.factorization (P i) := by
    have : k ≠ 0 := by
      rintro rfl
      simpa using hs.not_ge (Nat.prime_nth_prime j).one_lt.le
    omega
  apply exchange hm (Nat.prime_nth_prime i) (Nat.prime_nth_prime j) (pmono hij).ne
    (a := m.factorization (P i) - k) (b := 1)
  · change P i ^ (m.factorization (P i) - k) * P j ^ 1 <
      P i ^ m.factorization (P i) * P j ^ m.factorization (P j)
    rw [hz, pow_zero, mul_one, pow_one]
    calc
      _ < P i ^ (m.factorization (P i) - k) * P i ^ k :=
        Nat.mul_lt_mul_of_pos_left hs (pow_pos (Nat.prime_nth_prime i).pos _)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
  · change (m.factorization (P i) + 1) * (m.factorization (P j) + 1) ≤
      (m.factorization (P i) - k + 1) * (1 + 1)
    rw [hz]
    omega

private theorem support_range {m j : ℕ} (hm : IsHighlyComposite m)
    (hz : m.factorization (P j) = 0) (hpos : ∀ i < j, 0 < m.factorization (P i)) :
    m.primeFactors = (Finset.range j).image P := by
  ext p
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · intro hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.nth_count hprime
    have hn : m.factorization p ≠ 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    refine ⟨Nat.count Nat.Prime p, ?_, hpn⟩
    by_contra! h
    have he : m.factorization (P (Nat.count Nat.Prime p)) ≤ m.factorization (P j) :=
      exponent_mono hm h
    rw [hz, show P (Nat.count Nat.Prime p) = p from hpn] at he
    omega
  · rintro ⟨i, hi, rfl⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (hpos i hi).ne'

private theorem support_cutoff {m : ℕ} (hm : IsHighlyComposite m) :
    ∃ j, m.factorization (P j) = 0 ∧ (∀ i < j, 0 < m.factorization (P i)) ∧
      m.primeFactors.card = j := by
  have h : ∃ j, m.factorization (P j) = 0 :=
    ⟨m, Nat.factorization_eq_zero_of_lt (by change m < Nat.nth Nat.Prime m; have := Nat.add_two_le_nth_prime m; omega)⟩
  have hz := Nat.find_spec h
  have hp : ∀ i < Nat.find h, 0 < m.factorization (P i) :=
    fun i hi => Nat.pos_of_ne_zero (Nat.find_min h hi)
  refine ⟨Nat.find h, hz, hp, ?_⟩
  rw [support_range hm hz hp, Finset.card_image_of_injective _ pmono.injective, Finset.card_range]

private theorem bertrand_step (i : ℕ) : P (i + 1) ≤ 2 * P i := by
  obtain ⟨q, hq, hgt, hle⟩ := Nat.bertrand (P i) (Nat.prime_nth_prime i).ne_zero
  by_contra! h
  exact hgt.not_ge (Nat.le_nth_of_lt_nth_succ (hle.trans_lt h) hq)

private theorem fifth_prime : P 5 = 13 := by
  exact Nat.nth_count (by decide : Nat.Prime 13)

private theorem sixth_prime : P 6 = 17 := by
  exact Nat.nth_count (by decide : Nat.Prime 17)

-- Three applications of Bertrand bound the next unused prime by eight times the donor prime.
private theorem tail_bound {j : ℕ} (hj : 5 ≤ j) : P j < P (j - 3) ^ 2 := by
  rcases lt_or_ge j 7 with hj' | hj'
  · interval_cases j <;> simp [fifth_prime, sixth_prime, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven, P]
  · let i := j - 3
    have hji : j = i + 3 := by dsimp [i]; omega
    have hlow : 11 ≤ P i := by
      rw [← Nat.nth_prime_four_eq_eleven]
      exact pmono.monotone (by dsimp [i]; omega)
    have h1 := bertrand_step i
    have h2 := bertrand_step (i + 1)
    have h3 := bertrand_step (i + 2)
    have hle : P j ≤ 8 * P i := by rw [hji]; change P (i + 2 + 1) ≤ _; change P (i + 2) ≤ _ at h2; omega
    exact hle.trans_lt (by nlinarith)

private theorem equal_exponents {m : ℕ} (hm : IsHighlyComposite m)
    (hcard : 5 ≤ m.primeFactors.card) : InA161812 m := by
  refine ⟨fun _ _ h => exponent_mono hm h, ?_⟩
  obtain ⟨j, hz, hp, hc⟩ := support_cutoff hm
  have hj : 5 ≤ j := hc ▸ hcard
  let i := j - 3
  have hi1 : i + 1 < j := by dsimp [i]; omega
  have hi2 : i + 2 < j := by dsimp [i]; omega
  by_contra! h
  have h1 := lt_of_le_of_ne (exponent_mono hm (show i ≤ i + 1 by omega)) (h i (hp _ hi1))
  have h2 := lt_of_le_of_ne (exponent_mono hm (show i + 1 ≤ i + 1 + 1 by omega))
    (h (i + 1) (hp _ hi2))
  have hb := absent_bound hm (show i < j by omega) hz (tail_bound hj)
  have h3 := hp _ hi2
  change m.factorization (P (i + 1)) < m.factorization (P i) at h1
  change m.factorization (P (i + 2)) < m.factorization (P (i + 1)) at h2
  omega

private theorem small_support_tau {m B : ℕ} (hm : IsHighlyComposite m)
    (hB : m.primeFactors.card ≤ B) :
    tau m ≤ (2 * P (B + 1)) ^ B := by
  obtain ⟨j, hz, hp, hc⟩ := support_cutoff hm
  have hj : j < B + 1 := by omega
  have hz' : m.factorization (P (B + 1)) = 0 :=
    Nat.eq_zero_of_le_zero (show m.factorization (P (B + 1)) ≤ 0 from
      hz ▸ exponent_mono hm hj.le)
  have hs : P (B + 1) < P 0 ^ P (B + 1) := by
    change P (B + 1) < Nat.nth Nat.Prime 0 ^ P (B + 1)
    rw [Nat.nth_prime_zero_eq_two]
    exact Nat.lt_two_pow_self
  have hb := absent_bound hm (show 0 < B + 1 by omega) hz' hs
  change m.divisors.card ≤ _
  rw [Nat.card_divisors hm.1.ne']
  calc
    _ ≤ ∏ _p ∈ m.primeFactors, (2 * P (B + 1)) := by
      apply Finset.prod_le_prod'
      intro p hp'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (support_range hm hz hp ▸ hp')
      have he : m.factorization (P i) ≤ m.factorization (P 0) :=
        exponent_mono hm (Nat.zero_le i)
      omega
    _ ≤ _ := by
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 2) (Nat.prime_nth_prime (B + 1)).pos) hB

-- A power of two exceeds the divisor-count bound for any fixed support size.
private theorem exists_large_support (B : ℕ) :
    ∃ m, IsHighlyComposite m ∧ B < m.primeFactors.card := by
  let D := (2 * P (B + 1)) ^ B
  have hex : ∃ m, 0 < m ∧ D < tau m := by
    exact ⟨2 ^ D, by positivity, by rw [tau_pow Nat.prime_two]; omega⟩
  let m := Nat.find hex
  have hm : IsHighlyComposite m :=
    ⟨(Nat.find_spec hex).1, fun k hk hlt => by
      have hn : ¬ (0 < k ∧ D < tau k) := Nat.find_min hex hlt
      have hd : D < tau m := (Nat.find_spec hex).2
      change tau k < tau m
      omega⟩
  exact ⟨m, hm, lt_of_not_ge fun h => (Nat.find_spec hex).2.not_ge (small_support_tau hm h)⟩

private theorem records_infinite : (Set.ofPred IsRecord).Infinite := by
  classical
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  let m := Nat.find (exists_large_support B)
  have hm : IsHighlyComposite m ∧ B < m.primeFactors.card :=
    Nat.find_spec (exists_large_support B)
  have hcard : m.primeFactors.card ≤ m := by
    calc
      _ ≤ m.divisors.card := by
        rw [Nat.primeFactors_eq_to_filter_divisors_prime]
        exact Finset.card_filter_le _ _
      _ ≤ _ := Nat.card_divisors_le_self _
  have hr : IsRecord m := by
    refine ⟨?_, hm.1, fun k hk hhc => ?_⟩
    · by_contra! h
      have he : m = 1 := by have := hm.1.1; omega
      have := hm.2
      rw [he] at this
      simp at this
    · have hn := Nat.find_min (exists_large_support B) hk
      exact lt_of_le_of_lt (Nat.le_of_not_gt fun h => hn ⟨hhc, h⟩) hm.2
  exact hm.2.not_ge (hcard.trans (hB hr))

-- Verify the initial highly composite numbers using the factorization formula for divisor counts.
private def highs : List ℕ := [1,2,4,6,12,24,36,48,60,120,180,240,360,720,840]
private def fast (k : ℕ) : ℕ :=
  if k = 0 then 0 else k.primeFactors.prod (fun p => k.primeFactorsList.count p + 1)

private theorem fast_eq (k : ℕ) : fast k = k.divisors.card := by
  by_cases hk : k = 0
  · simp [hk, fast]
  · rw [fast, if_neg hk, Nat.card_divisors hk]
    simp only [Nat.primeFactorsList_count_eq]

private def check (k : ℕ) : Prop :=
  (∀ m ∈ highs, k < m → fast k < fast m) ∧
    (k = 0 ∨ k ∈ highs ∨ ∃ m ∈ highs, m < k ∧ fast k ≤ fast m)
private instance (k : ℕ) : Decidable (check k) := by unfold check; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check_all : ∀ k : Fin 841, check k := by decide +kernel

private theorem hc_iff_mem_highs {k : ℕ} (hk : k ≤ 840) :
    IsHighlyComposite k ↔ k ∈ highs := by
  constructor
  · intro hc
    rcases (check_all ⟨k, by omega⟩).2 with hz | hh | ⟨j, hj, hlt, ht⟩
    · exact (hc.1.ne' hz).elim
    · exact hh
    · have hjpos : ∀ j ∈ highs, 0 < j := by decide
      rw [fast_eq, fast_eq] at ht
      exact (hc.2 j (hjpos j hj) hlt).not_ge ht |>.elim
  · intro h
    have hjpos : ∀ j ∈ highs, 0 < j := by decide
    refine ⟨hjpos k h, fun j _ hjk => ?_⟩
    have ht := (check_all ⟨j, by omega⟩).1 k h hjk
    rwa [fast_eq, fast_eq] at ht

private def early : List ℕ := [2, 6, 60, 840]

private def recordCheck (k : ℕ) : Prop :=
  2 ≤ k ∧ k ∈ highs ∧
    ∀ j ∈ highs, j < k → j.primeFactors.card < k.primeFactors.card

private instance (k : ℕ) : Decidable (recordCheck k) := by
  unfold recordCheck
  infer_instance

private theorem early_check : ∀ k ∈ highs, recordCheck k ↔ k ∈ early := by
  decide +kernel

private theorem early_subset : ∀ k ∈ early, k ∈ highs := by decide

private theorem record_iff_mem_early {k : ℕ} (hk : k ≤ 840) :
    IsRecord k ↔ k ∈ early := by
  have he : IsRecord k ↔ recordCheck k := by
    unfold IsRecord recordCheck
    rw [hc_iff_mem_highs hk]
    constructor
    · rintro ⟨h2, hh, hr⟩
      exact ⟨h2, hh, fun j hj hjk => hr j hjk ((hc_iff_mem_highs (hjk.le.trans hk)).2 hj)⟩
    · rintro ⟨h2, hh, hr⟩
      exact ⟨h2, hh, fun j hjk hj => hr j ((hc_iff_mem_highs (hjk.le.trans hk)).1 hj) hjk⟩
  constructor
  · intro h
    exact (early_check k (he.mp h).2.1).mp (he.mp h)
  · intro h
    exact he.mpr ((early_check k (early_subset k h)).mpr h)

private theorem early_nth {k i : ℕ} (hk : k ≤ 840) (hm : k ∈ early)
    (hi : Nat.count (· ∈ early) k = i) : Nat.nth IsRecord i = k := by
  classical
  have hr := (record_iff_mem_early hk).mpr hm
  have hc : Nat.count IsRecord k = Nat.count (· ∈ early) k := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr fun j hj => record_iff_mem_early ((Finset.mem_range.mp hj).le.trans hk)
  rw [← hi, ← hc]
  exact Nat.nth_count hr

private theorem early_one : Nat.nth IsRecord 1 = 6 :=
  early_nth (by decide) (by decide) (by decide +kernel)

private theorem early_two : Nat.nth IsRecord 2 = 60 :=
  early_nth (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem early_three : Nat.nth IsRecord 3 = 840 :=
  early_nth (by decide) (by decide) (by decide +kernel)

private theorem early_equal {m : ℕ} (hm : IsHighlyComposite m)
    (h : m = 6 ∨ m = 60 ∨ m = 840) : InA161812 m := by
  refine ⟨fun _ _ h => exponent_mono hm h, ?_⟩
  rcases h with rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    simp only [Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, ← Nat.primeFactorsList_count_eq]
    decide +kernel
  · refine ⟨1, ?_⟩
    simp only [Nat.reduceAdd, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, ← Nat.primeFactorsList_count_eq]
    decide +kernel
  · refine ⟨2, ?_⟩
    simp only [Nat.reduceAdd, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, ← Nat.primeFactorsList_count_eq]
    decide +kernel

theorem solve : ∀ n : ℕ, 1 < n → InA161812 (c n) := by
  intro n hn
  have hr : IsRecord (c n) := Nat.nth_mem_of_infinite records_infinite _
  rcases lt_or_ge 4 n with h | h
  · have hlt : 840 < c n := by
      rw [← early_three]
      exact Nat.nth_strictMono records_infinite (show 3 < n - 1 by omega)
    have h840 : IsRecord 840 := (record_iff_mem_early le_rfl).mpr (by decide)
    have hc := hr.2.2 840 hlt h840.2.1
    have hcard : (840 : ℕ).primeFactors.card = 4 := by decide +kernel
    rw [hcard] at hc
    exact equal_exponents hr.2.1 hc
  · apply early_equal hr.2.1
    interval_cases n <;> simp [c, early_one, early_two, early_three]

end OMA.A161894Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a161894.main :=
  OMA.A161894Proof.solve
