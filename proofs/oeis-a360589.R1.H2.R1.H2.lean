import OMAReductions.R_oeis_a360589_R1_H2_R1

namespace A360589H2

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

private lemma size_bounds_aux {S q : ℕ} (hS : 0 < S)
    (hm : ∀ r ∈ S.primeFactors, r ≤ q) (hk : 0 < S.primeFactors.card) :
    ∃ Z : ℕ, S ≤ (∏ r ∈ S.primeFactors, r) * q ^ Z ∧
      2 ^ (S.primeFactors.card - 1) * (2 + Z) ≤ S.divisors.card := by
  let k := S.primeFactors.card
  let z : ℕ → ℕ := fun r => S.factorization r - 1
  let Z := S.primeFactors.sum z
  have hz_eq : ∀ r ∈ S.primeFactors, S.factorization r = z r + 1 := by
    intro r hr
    have hne : S.factorization r ≠ 0 :=
      Finsupp.mem_support_iff.mp (show r ∈ S.factorization.support from hr)
    dsimp [z]; omega
  refine ⟨Z, ?_, ?_⟩
  · calc S = S.primeFactors.prod (fun r => r ^ S.factorization r) :=
          (Nat.prod_factorization_pow_eq_self hS.ne').symm
      _ ≤ S.primeFactors.prod (fun r => r * q ^ z r) := by
          apply Finset.prod_le_prod'
          intro r hr
          rw [hz_eq r hr, pow_succ, mul_comm]
          exact Nat.mul_le_mul_left r (Nat.pow_le_pow_left (hm r hr) _)
      _ = (∏ r ∈ S.primeFactors, r) * q ^ Z := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  · rw [Nat.card_divisors hS.ne']
    have he : S.primeFactors.prod (fun r => S.factorization r + 1) =
        S.primeFactors.prod (fun r => 2 + z r) := by
      apply Finset.prod_congr rfl
      intro r hr; rw [hz_eq r hr]; omega
    have hpl := prod_linear S.primeFactors z
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by dsimp [k]; omega
      nth_rw 1 [this]; rw [pow_succ']
    rw [he]
    change 2 ^ k * (2 + Z) ≤ 2 * S.primeFactors.prod (fun r => 2 + z r) at hpl
    rw [h2k] at hpl
    nlinarith

private lemma div_bound_offset_pos {S q Rmax k B C : ℕ} (hS : 0 < S)
    (hm : ∀ r ∈ S.primeFactors, r ≤ q) (hk_eq : S.primeFactors.card = k) (hk : 0 < k)
    (hR : ∏ r ∈ S.primeFactors, r ≤ Rmax)
    (hbase : 2 ^ C * Rmax ^ B < 2 ^ (2 ^ k + 1))
    (hslope : q ^ B ≤ 2 ^ (2 ^ (k - 1))) :
    B * Nat.log 2 S + C ≤ S.divisors.card := by
  obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux hS hm (by omega)
  rw [hk_eq] at hd_ge
  have h2L : 2 ^ Nat.log 2 S ≤ Rmax * q ^ Z :=
    (Nat.pow_log_le_self 2 hS.ne').trans (hS_le.trans (Nat.mul_le_mul_right _ hR))
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    nth_rw 1 [this]; rw [pow_succ']
  have hlt : 2 ^ (B * Nat.log 2 S + C) < 2 ^ (2 ^ k + 1 + 2 ^ (k - 1) * Z) := by
    calc 2 ^ (B * Nat.log 2 S + C)
        = 2 ^ C * (2 ^ Nat.log 2 S) ^ B := by rw [pow_add, mul_comm B, pow_mul, mul_comm]
      _ ≤ 2 ^ C * (Rmax * q ^ Z) ^ B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L B)
      _ = (2 ^ C * Rmax ^ B) * (q ^ B) ^ Z := by
          rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, mul_comm Z B]
      _ < 2 ^ (2 ^ k + 1) * (2 ^ (2 ^ (k - 1))) ^ Z := by
          have hqZ : (q ^ B) ^ Z ≤ (2 ^ (2 ^ (k - 1))) ^ Z := Nat.pow_le_pow_left hslope Z
          have hpos : 0 < (2 ^ (2 ^ (k - 1))) ^ Z := by positivity
          have h1 : (2 ^ C * Rmax ^ B) * (q ^ B) ^ Z ≤ (2 ^ C * Rmax ^ B) * (2 ^ (2 ^ (k - 1))) ^ Z :=
            Nat.mul_le_mul_left _ hqZ
          exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hbase hpos)
      _ = 2 ^ (2 ^ k + 1 + 2 ^ (k - 1) * Z) := by rw [← pow_mul, ← pow_add]
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  nlinarith [h2k, congrArg (fun x : ℕ => x * Z) h2k]

private lemma div_bound_offset_neg {S q Rmax k B : ℕ} (hS : 0 < S)
    (hm : ∀ r ∈ S.primeFactors, r ≤ q) (hk_eq : S.primeFactors.card = k) (hk : 0 < k)
    (hR : ∏ r ∈ S.primeFactors, r ≤ Rmax)
    (hbase : Rmax ^ B < 2 ^ (2 ^ k + B + 1))
    (hslope : q ^ B ≤ 2 ^ (2 ^ (k - 1))) :
    B * (Nat.log 2 S - 1) ≤ S.divisors.card := by
  by_cases hL0 : Nat.log 2 S = 0
  · simp [hL0]
  obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux hS hm (by omega)
  rw [hk_eq] at hd_ge
  have h2L : 2 ^ Nat.log 2 S ≤ Rmax * q ^ Z :=
    (Nat.pow_log_le_self 2 hS.ne').trans (hS_le.trans (Nat.mul_le_mul_right _ hR))
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    nth_rw 1 [this]; rw [pow_succ']
  have hlt : 2 ^ (B * Nat.log 2 S) < 2 ^ (2 ^ k + B + 1 + 2 ^ (k - 1) * Z) := by
    calc 2 ^ (B * Nat.log 2 S)
        = (2 ^ Nat.log 2 S) ^ B := by rw [mul_comm B, pow_mul]
      _ ≤ (Rmax * q ^ Z) ^ B := Nat.pow_le_pow_left h2L B
      _ = Rmax ^ B * (q ^ B) ^ Z := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm Z B]
      _ < 2 ^ (2 ^ k + B + 1) * (2 ^ (2 ^ (k - 1))) ^ Z := by
          have hqZ : (q ^ B) ^ Z ≤ (2 ^ (2 ^ (k - 1))) ^ Z := Nat.pow_le_pow_left hslope Z
          have hpos : 0 < (2 ^ (2 ^ (k - 1))) ^ Z := by positivity
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hqZ) (Nat.mul_lt_mul_of_pos_right hbase hpos)
      _ = 2 ^ (2 ^ k + B + 1 + 2 ^ (k - 1) * Z) := by rw [← pow_mul, ← pow_add]
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have hsub : B * (Nat.log 2 S - 1) + B = B * Nat.log 2 S := by
    have : (Nat.log 2 S - 1) + 1 = Nat.log 2 S := by omega
    calc B * (Nat.log 2 S - 1) + B = B * ((Nat.log 2 S - 1) + 1) := by ring
      _ = B * Nat.log 2 S := by rw [this]
  nlinarith [h2k, congrArg (fun x : ℕ => x * Z) h2k]

private lemma card_divisors_two_pow (e : ℕ) : (2 ^ e).divisors.card = e + 1 := by
  rw [Nat.card_divisors (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0))]
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · simp
  · rw [Nat.primeFactors_pow 2 hpos.ne', Nat.prime_two.primeFactors, Finset.prod_singleton,
      Nat.prime_two.factorization_pow]
    simp

private lemma card_divisors_prime_mul_two_pow {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (e : ℕ) :
    (r * 2 ^ e).divisors.card = 2 * (e + 1) := by
  have hcop : r.Coprime (2 ^ e) := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right e
  rw [hcop.card_divisors_mul, hr.divisors, Finset.card_pair hr.ne_one.symm, card_divisors_two_pow]

private lemma primeFactors_two_pow_sub {A : Finset ℕ} {p : ℕ} (h2 : 2 ∈ A) (e : ℕ) :
    (2 ^ e).primeFactors ⊆ insert p A := by
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp
    (hrp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))
  exact Finset.mem_insert.mpr (Or.inr (hr2 ▸ h2))

private lemma primeFactors_prime_mul_two_pow_sub {A : Finset ℕ} {p r : ℕ} (hr : r.Prime)
    (h2 : 2 ∈ A) (hr_in : r ∈ insert p A) (e : ℕ) :
    (r * 2 ^ e).primeFactors ⊆ insert p A := by
  rw [Nat.primeFactors_mul hr.ne_zero (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0)), hr.primeFactors]
  refine Finset.union_subset ?_ (primeFactors_two_pow_sub h2 e)
  intro x hx; rw [Finset.mem_singleton.mp hx]; exact hr_in

private lemma cand_pow2 {A : Finset ℕ} {p q S : ℕ} (h2 : 2 ∈ A) (hS : 0 < S) (h2pq : 2 * p < q) :
    let T := 2 ^ (Nat.log 2 S + 1)
    S ≤ T ∧ p * T < q * S ∧ T.primeFactors ⊆ insert p A ∧ T.divisors.card = Nat.log 2 S + 2 := by
  dsimp only
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) S).le, ?_,
    primeFactors_two_pow_sub h2 _, card_divisors_two_pow _⟩
  have h1 : 2 ^ (Nat.log 2 S + 1) ≤ 2 * S := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hS.ne')
  have h2' : p * 2 ^ (Nat.log 2 S + 1) ≤ p * (2 * S) := Nat.mul_le_mul_left p h1
  have h3 : 2 * p * S < q * S := Nat.mul_lt_mul_of_pos_right h2pq hS
  linarith

private lemma cand_three_halves {A : Finset ℕ} {p q S : ℕ} (h2 : 2 ∈ A) (h3 : 3 ∈ insert p A)
    (hS : 2 ≤ S) (h3pq : 3 * p < 2 * q) :
    ∃ T : ℕ, S ≤ T ∧ p * T < q * S ∧ T.primeFactors ⊆ insert p A ∧
      T.divisors.card ≤ max (Nat.log 2 S + 2) (2 * Nat.log 2 S) := by
  set L := Nat.log 2 S
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have h2L : 2 ^ L ≤ S := Nat.pow_log_le_self 2 (by omega)
  have hS_lt : S < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  by_cases hmid : S ≤ 3 * 2 ^ (L - 1)
  · refine ⟨3 * 2 ^ (L - 1), hmid, ?_,
      primeFactors_prime_mul_two_pow_sub Nat.prime_three h2 h3 (L - 1), ?_⟩
    · have hpow : 2 * 2 ^ (L - 1) = 2 ^ L := by
        have : L = (L - 1) + 1 := by omega
        nth_rw 2 [this]; rw [pow_succ']
      have h1 : 2 * (p * (3 * 2 ^ (L - 1))) = 3 * p * (2 * 2 ^ (L - 1)) := by ring
      rw [hpow] at h1
      have h2' : 3 * p * 2 ^ L ≤ 3 * p * S := Nat.mul_le_mul_left _ h2L
      have h3' : 3 * p * S < 2 * q * S := Nat.mul_lt_mul_of_pos_right h3pq (by omega)
      linarith
    · rw [card_divisors_prime_mul_two_pow Nat.prime_three (by decide)]
      have : L - 1 + 1 = L := by omega
      rw [this]
      exact le_max_right _ _
  · refine ⟨2 ^ (L + 1), hS_lt.le, ?_, primeFactors_two_pow_sub h2 (L + 1), ?_⟩
    · by_cases hp0 : p = 0
      · subst hp0; simp; exact ⟨by omega, by omega⟩
      have hpow : 2 ^ (L + 1) = 4 * 2 ^ (L - 1) := by
        have : L + 1 = (L - 1) + 2 := by omega
        rw [this, pow_add]; ring
      have h1 : 3 * 2 ^ (L + 1) = 4 * (3 * 2 ^ (L - 1)) := by rw [hpow]; ring
      have h2' : 3 * 2 ^ (L + 1) < 4 * S := by omega
      have h3' : 6 * (p * 2 ^ (L + 1)) < 8 * (p * S) := by
        have := Nat.mul_lt_mul_of_pos_left h2' (show 0 < 2 * p by omega)
        linarith
      have h4' : 9 * (p * S) < 6 * (q * S) := by
        have := Nat.mul_lt_mul_of_pos_right h3pq (show 0 < S by omega)
        linarith
      omega
    · rw [card_divisors_two_pow]
      exact le_max_left _ _

private lemma odd_div_le_19 :
    ∀ u : ℕ, u ≤ 19 → u % 2 = 1 →
      (u = 1 ∧ u.divisors.card = 1) ∨
      (3 ≤ u ∧ u.divisors.card ≤ 2) ∨
      (9 ≤ u ∧ u ≤ 13 ∧ u.divisors.card ≤ 3) ∨
      (15 ≤ u ∧ u.divisors.card ≤ 4) := by
  decide +kernel

private lemma cand_dyadic_le19 {A : Finset ℕ} {p q S : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpA : p ∉ A) (hpq : p < q) (h2 : 2 ∈ A)
    (hlow : ∀ r : ℕ, r.Prime → r < p → r ∈ A) (hS : 0 < S) (heS : S.primeFactors = insert q A)
    (hp19 : p ≤ 19) :
    ∃ T : ℕ, S ≤ T ∧ p * T < q * S ∧ T.primeFactors ⊆ insert p A ∧
      (T.divisors.card ≤ Nat.log 2 S + 2 ∨
       T.divisors.card ≤ 2 * (Nat.log 2 S + 1) ∨
       (9 ≤ p ∧ T.divisors.card ≤ 3 * (Nat.log 2 S - 1)) ∨
       (15 ≤ p ∧ T.divisors.card ≤ 4 * (Nat.log 2 S - 1))) := by
  have hp_ne2 : p ≠ 2 := fun h => hpA (h ▸ h2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp_ne2; omega
  have hq_odd : q % 2 = 1 := by obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega); omega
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
    rw [ha0, pow_zero, mul_one] at ha_spec; omega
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
    rw [mul_comm]; omega
  have hT_lt_add : T < S + 2 ^ a := by
    have hdm := Nat.div_add_mod (S + 2 ^ a - 1) (2 ^ a)
    change ((S + 2 ^ a - 1) / 2 ^ a) * 2 ^ a < S + 2 ^ a
    rw [mul_comm]; omega
  have hT_lt_2S : T < 2 * S := by omega
  have hpT_lt : p * T < q * S := by
    have h1 : p * T < p * (S + 2 ^ a) := Nat.mul_lt_mul_of_pos_left hT_lt_add hp.pos
    have h2' : p * (S + 2 ^ a) = p * S + p * 2 ^ a := by ring
    have h3 : (p + 2) * S ≤ q * S := Nat.mul_le_mul_right S hpq2
    nlinarith
  have hm_pos : 0 < m := Nat.div_pos (by omega) h2a_pos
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
    · have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp
        (hrp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr2))
      exact Finset.mem_insert.mpr (Or.inr (hr_eq2 ▸ h2))
  refine ⟨T, hS_le_T, hpT_lt, hT_pf, ?_⟩
  let v := m.factorization 2
  let u := ordCompl[2] m
  have hu_pos : 0 < u := Nat.ordCompl_pos 2 hm_pos.ne'
  have hu_le_p : u ≤ p := (Nat.le_of_dvd hm_pos (Nat.ordCompl_dvd m 2)).trans hm_le_p
  have hnd2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hm_pos.ne'
  have hu_odd : u % 2 = 1 := by omega
  have hT_eq : T = 2 ^ (a + v) * u := by
    have hm_eq : 2 ^ v * u = m := Nat.ordProj_mul_ordCompl_eq_self m 2
    change m * 2 ^ a = 2 ^ (a + v) * u
    rw [← hm_eq, pow_add]; ring
  have hcop : (2 ^ (a + v)).Coprime u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).pow_left (a + v)
  have hT_div : T.divisors.card = (a + v + 1) * u.divisors.card := by
    rw [hT_eq, hcop.card_divisors_mul, card_divisors_two_pow]
  have hS_lt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  rcases odd_div_le_19 u (by omega) hu_odd with ⟨hu1, hdu⟩ | ⟨hu3, hdu⟩ | ⟨hu9, _, hdu⟩ | ⟨hu15, hdu⟩
  · left
    have hpow : 2 ^ (a + v) < 2 ^ (Nat.log 2 S + 2) := by
      rw [hT_eq, hu1, mul_one] at hT_lt_2S
      rw [pow_succ']; omega
    have hav := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    rw [hT_div, hdu, mul_one]; omega
  · right; left
    have hpow : 2 ^ (a + v) < 2 ^ (Nat.log 2 S + 1) := by
      have : 2 ^ (a + v) * 3 ≤ T := by rw [hT_eq]; exact Nat.mul_le_mul_left _ hu3
      omega
    have hav := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    rw [hT_div]
    have : (a + v + 1) * u.divisors.card ≤ (Nat.log 2 S + 1) * 2 :=
      Nat.mul_le_mul (by omega) hdu
    omega
  · right; right; left
    refine ⟨by omega, ?_⟩
    have hpow : 2 ^ (a + v + 2) < 2 ^ (Nat.log 2 S + 1) := by
      have h1 : 2 ^ (a + v) * 9 ≤ T := by rw [hT_eq]; exact Nat.mul_le_mul_left _ hu9
      have h2' : 2 ^ (a + v + 2) = 4 * 2 ^ (a + v) := by rw [pow_add]; ring
      omega
    have hav := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    rw [hT_div]
    have : (a + v + 1) * u.divisors.card ≤ (Nat.log 2 S - 1) * 3 :=
      Nat.mul_le_mul (by omega) hdu
    omega
  · right; right; right
    refine ⟨by omega, ?_⟩
    have hpow : 2 ^ (a + v + 2) < 2 ^ (Nat.log 2 S + 1) := by
      have h1 : 2 ^ (a + v) * 15 ≤ T := by rw [hT_eq]; exact Nat.mul_le_mul_left _ hu15
      have h2' : 2 ^ (a + v + 2) = 4 * 2 ^ (a + v) := by rw [pow_add]; ring
      omega
    have hav := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    rw [hT_div]
    have : (a + v + 1) * u.divisors.card ≤ (Nat.log 2 S - 1) * 4 :=
      Nat.mul_le_mul (by omega) hdu
    omega

-- Two-prime surplus lower bounds

private def extraSet (p q S : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 S).filter (fun y : ℕ => y.primeFactors ⊆ {2, p})).filter
    (fun y => S < q ^ (y.factorization p) * ordCompl[p] y)

private def extraExact (p q S : ℕ) : ℕ :=
  (Finset.Icc 1 (Nat.log 2 S)).sum fun j =>
    if p ^ j ≤ S then
      let a := Nat.log 2 (S / p ^ j)
      let b := if q ^ j ≤ S then Nat.log 2 (S / q ^ j) + 1 else 0
      a + 1 - b
    else 0

private lemma extraExact_le_card {p q S : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : 0 < q) (_hS : 0 < S) :
    extraExact p q S ≤ (extraSet p q S).card := by
  let J := (Finset.Icc 1 (Nat.log 2 S)).filter (fun j => p ^ j ≤ S)
  let bnd (j : ℕ) : ℕ := if q ^ j ≤ S then Nat.log 2 (S / q ^ j) + 1 else 0
  let top (j : ℕ) : ℕ := Nat.log 2 (S / p ^ j) + 1
  let dom : Finset (Σ _ : ℕ, ℕ) := J.sigma fun j => Finset.Ico (bnd j) (top j)
  have hcard_dom : dom.card = extraExact p q S := by
    rw [Finset.card_sigma]
    simp only [Nat.card_Ico, extraExact, J, bnd, top]
    rw [Finset.sum_filter]
  rw [← hcard_dom]
  refine Finset.card_le_card_of_injOn (fun x => 2 ^ x.2 * p ^ x.1) ?_ ?_
  · intro ⟨j, i⟩ hx
    obtain ⟨hj, hi⟩ := Finset.mem_sigma.mp hx
    have hpj : p ^ j ≤ S := (Finset.mem_filter.mp hj).2
    obtain ⟨hib, hit⟩ := Finset.mem_Ico.mp hi
    have hnd : ¬ p ∣ 2 ^ i := fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hfac : (2 ^ i * p ^ j).factorization p = j := by
      rw [Nat.factorization_mul (pow_ne_zero i (by decide)) (pow_ne_zero j hp.ne_zero),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, hp.factorization_pow]
      simp
    have hoc : ordCompl[p] (2 ^ i * p ^ j) = 2 ^ i := by
      rw [mul_comm, Nat.ordCompl_pow_mul_of_not_dvd j hp hnd]
    have hpos : 1 ≤ 2 ^ i * p ^ j := Nat.mul_pos (Nat.two_pow_pos i) (pow_pos hp.pos j)
    have hle : 2 ^ i * p ^ j ≤ S := by
      have hi_le : i ≤ Nat.log 2 (S / p ^ j) := by dsimp [top] at hit; omega
      have h1 : 2 ^ i ≤ S / p ^ j := (Nat.pow_le_pow_right (by decide) hi_le).trans
        (Nat.pow_log_le_self 2 (Nat.div_pos hpj (pow_pos hp.pos j)).ne')
      exact (Nat.mul_le_mul_right (p ^ j) h1).trans (Nat.div_mul_le_self S (p ^ j))
    have hpf : (2 ^ i * p ^ j).primeFactors ⊆ {2, p} := by
      rw [Nat.primeFactors_mul (pow_ne_zero i (by decide)) (pow_ne_zero j hp.ne_zero)]
      apply Finset.union_subset
      · intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hr2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp
          (hrp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))
        simp [hr2]
      · intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hr_eq := (Nat.prime_dvd_prime_iff_eq hrp hp).mp
          (hrp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))
        simp [hr_eq]
    have hgt : S < q ^ j * 2 ^ i := by
      dsimp only [bnd] at hib
      by_cases hqj : q ^ j ≤ S
      · rw [if_pos hqj] at hib
        have hlt1 : S / q ^ j < 2 ^ (Nat.log 2 (S / q ^ j) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (S / q ^ j)
        have hlt2 : S / q ^ j < 2 ^ i :=
          lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) hib)
        have hdm := Nat.div_add_mod S (q ^ j)
        have hml := Nat.mod_lt S (pow_pos hq j)
        have hmul : q ^ j * (S / q ^ j + 1) ≤ q ^ j * 2 ^ i := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · have h1 : S < q ^ j := by omega
        exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hpf⟩, ?_⟩
    dsimp only
    rw [hoc, hfac]
    exact hgt
  · intro ⟨j1, i1⟩ _ ⟨j2, i2⟩ _ heq
    dsimp only at heq
    have hnd1 : ¬ p ∣ 2 ^ i1 := fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hnd2 : ¬ p ∣ 2 ^ i2 := fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    have hj_eq : j1 = j2 := by
      have hf := congrArg (fun n => n.factorization p) heq
      rw [Nat.factorization_mul (pow_ne_zero i1 (by decide)) (pow_ne_zero j1 hp.ne_zero),
        Nat.factorization_mul (pow_ne_zero i2 (by decide)) (pow_ne_zero j2 hp.ne_zero)] at hf
      simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd1,
        Nat.factorization_eq_zero_of_not_dvd hnd2, zero_add, hp.factorization_pow,
        Finsupp.single_eq_same] at hf
      exact hf
    subst hj_eq
    have hi_pow : 2 ^ i1 = 2 ^ i2 := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j1) heq
    have hi_eq : i1 = i2 := Nat.pow_right_injective (by decide : 1 < 2) hi_pow
    subst hi_eq
    rfl

private def extraLB (p q L : ℕ) : ℕ :=
  (Finset.Icc 1 L).sum fun j =>
    if p ^ j ≤ 2 ^ L then
      min (Nat.log 2 (q ^ j / p ^ j)) (Nat.log 2 (2 ^ L / p ^ j) + 1)
    else 0

private lemma extraLB_le_extraExact {p q S : ℕ} (hp : 0 < p) (hq : 0 < q) (hS : 0 < S) :
    extraLB p q (Nat.log 2 S) ≤ extraExact p q S := by
  unfold extraLB extraExact
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hpj : p ^ j ≤ 2 ^ Nat.log 2 S
  · have h2L : 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 hS.ne'
    have hpjS : p ^ j ≤ S := hpj.trans h2L
    rw [if_pos hpj, if_pos hpjS]
    have ha_le : Nat.log 2 (2 ^ Nat.log 2 S / p ^ j) ≤ Nat.log 2 (S / p ^ j) :=
      Nat.log_mono_right (Nat.div_le_div_right h2L)
    by_cases hqj : q ^ j ≤ S
    · rw [if_pos hqj]
      set r := Nat.log 2 (q ^ j / p ^ j)
      set b0 := Nat.log 2 (S / q ^ j)
      have hr_le : r ≤ Nat.log 2 (S / p ^ j) + 1 - (b0 + 1) := by
        by_cases hq_pos : q ^ j / p ^ j = 0
        · simp [r, hq_pos]
        have hr_pow : 2 ^ r * p ^ j ≤ q ^ j :=
          (Nat.mul_le_mul_right (p ^ j) (Nat.pow_log_le_self 2 hq_pos)).trans
            (Nat.div_mul_le_self (q ^ j) (p ^ j))
        have hb_pow : 2 ^ b0 * q ^ j ≤ S :=
          (Nat.mul_le_mul_right (q ^ j) (Nat.pow_log_le_self 2 (Nat.div_pos hqj (pow_pos hq j)).ne')).trans
            (Nat.div_mul_le_self S (q ^ j))
        have hcomb : 2 ^ (b0 + r) * p ^ j ≤ S := by
          calc 2 ^ (b0 + r) * p ^ j = 2 ^ b0 * (2 ^ r * p ^ j) := by rw [pow_add, mul_assoc]
            _ ≤ 2 ^ b0 * q ^ j := Nat.mul_le_mul_left _ hr_pow
            _ ≤ S := hb_pow
        have hdiv_le : 2 ^ (b0 + r) ≤ S / p ^ j :=
          (Nat.le_div_iff_mul_le (pow_pos hp j)).mpr hcomb
        have hlog_le : b0 + r ≤ Nat.log 2 (S / p ^ j) :=
          Nat.le_log_of_pow_le (by decide : 1 < 2) hdiv_le
        omega
      exact (min_le_left _ _).trans hr_le
    · rw [if_neg hqj]
      exact (min_le_right _ _).trans (by dsimp only; omega)
  · rw [if_neg hpj]; exact Nat.zero_le _

private lemma sum_Icc_one (M : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 M, k = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    linarith

private lemma extraLB_quad {p q c w L : ℕ} (hp : 3 ≤ p) (hc : 1 ≤ c)
    (h2pq : 2 * p ^ c ≤ q ^ c) (hpw : p ^ c ≤ 2 ^ w) (hLw : w ≤ L) :
    let M := (L - w) / (w + 1)
    c * (M * (M + 1) / 2) ≤ extraLB p q L := by
  intro M
  by_cases hM : M = 0
  · simp [hM]
  have hcw : c < w := by
    by_contra hge
    have h1 : 2 ^ w ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ c < 3 ^ c := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
    have h3 : 3 ^ c ≤ p ^ c := Nat.pow_le_pow_left hp c
    omega
  have hp_le_q : p ≤ q := by
    by_contra hlt
    have : q ^ c ≤ p ^ c := Nat.pow_le_pow_left (by omega) c
    have : 0 < p ^ c := pow_pos (by omega) c
    omega
  let dom := (Finset.Icc 1 M) ×ˢ (Finset.range c)
  let f : ℕ × ℕ → ℕ := fun rs => c * rs.1 + rs.2
  have hinj : Set.InjOn f (dom : Set (ℕ × ℕ)) := by
    intro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
    have hs1 : s1 < c := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
    have hs2 : s2 < c := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
    dsimp only [f] at heq
    have hr : r1 = r2 := by
      have hdiv1 : (c * r1 + s1) / c = r1 := by
        rw [Nat.mul_add_div (by omega : 0 < c), Nat.div_eq_of_lt hs1, add_zero]
      have hdiv2 : (c * r2 + s2) / c = r2 := by
        rw [Nat.mul_add_div (by omega : 0 < c), Nat.div_eq_of_lt hs2, add_zero]
      rw [← hdiv1, heq, hdiv2]
    subst hr
    exact Prod.ext rfl (by omega)
  have hsub : dom.image f ⊆ Finset.Icc 1 L := by
    intro j hj
    obtain ⟨⟨r, s⟩, hrs, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hr, hs⟩ := Finset.mem_product.mp hrs
    obtain ⟨hr1, hrM⟩ := Finset.mem_Icc.mp hr
    dsimp only at hr1 hrM
    have hsc : s < c := Finset.mem_range.mp hs
    have hMbound : (w + 1) * M + w ≤ L := by
      have h1 : M * (w + 1) ≤ L - w := Nat.div_mul_le_self (L - w) (w + 1)
      have h2 : (w + 1) * M = M * (w + 1) := mul_comm _ _
      omega
    have h1 : 1 ≤ c * r + s := by nlinarith
    have h2 : c * r + s ≤ L := by nlinarith
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hsum_ge : dom.sum (fun rs => rs.1) ≤ extraLB p q L := by
    unfold extraLB
    have hstep1 : dom.sum (fun rs => rs.1) ≤
        dom.sum (fun rs =>
          if p ^ (f rs) ≤ 2 ^ L then
            min (Nat.log 2 (q ^ (f rs) / p ^ (f rs))) (Nat.log 2 (2 ^ L / p ^ (f rs)) + 1)
          else 0) := by
      refine Finset.sum_le_sum fun ⟨r, s⟩ hrs => ?_
      obtain ⟨hr, hs⟩ := Finset.mem_product.mp hrs
      obtain ⟨hr1, hrM⟩ := Finset.mem_Icc.mp hr
      dsimp only at hr1 hrM
      have hsc : s < c := Finset.mem_range.mp hs
      have hMbound : (w + 1) * M + w ≤ L := by
        have h1 : M * (w + 1) ≤ L - w := Nat.div_mul_le_self (L - w) (w + 1)
        have h2 : (w + 1) * M = M * (w + 1) := mul_comm _ _
        omega
      have hps : p ^ s ≤ 2 ^ w := (Nat.pow_le_pow_right (by omega) (by omega : s ≤ c)).trans hpw
      have hpj_le : 2 ^ r * p ^ (c * r + s) ≤ 2 ^ L := by
        calc 2 ^ r * p ^ (c * r + s)
            = 2 ^ r * ((p ^ c) ^ r * p ^ s) := by rw [pow_add, pow_mul]
          _ ≤ 2 ^ r * ((2 ^ w) ^ r * 2 ^ w) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hpw r) hps)
          _ = 2 ^ ((w + 1) * r + w) := by
              rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by nlinarith)
      have hpj_le2L : p ^ (c * r + s) ≤ 2 ^ L :=
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r)).trans hpj_le
      dsimp only [f]
      rw [if_pos hpj_le2L]
      have hr_le_right : r ≤ Nat.log 2 (2 ^ L / p ^ (c * r + s)) + 1 := by
        have hdiv : 2 ^ r ≤ 2 ^ L / p ^ (c * r + s) :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr hpj_le
        exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hdiv).trans (Nat.le_succ _)
      have hr_le_left : r ≤ Nat.log 2 (q ^ (c * r + s) / p ^ (c * r + s)) := by
        have hq_ge : 2 ^ r * p ^ (c * r + s) ≤ q ^ (c * r + s) := by
          calc 2 ^ r * p ^ (c * r + s)
              = (2 * p ^ c) ^ r * p ^ s := by rw [mul_pow, pow_add, pow_mul, mul_assoc]
            _ ≤ (q ^ c) ^ r * q ^ s :=
                Nat.mul_le_mul (Nat.pow_le_pow_left h2pq r) (Nat.pow_le_pow_left hp_le_q s)
            _ = q ^ (c * r + s) := by rw [← pow_mul, ← pow_add]
        have hdiv : 2 ^ r ≤ q ^ (c * r + s) / p ^ (c * r + s) :=
          (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr hq_ge
        exact Nat.le_log_of_pow_le (by decide : 1 < 2) hdiv
      exact le_min hr_le_left hr_le_right
    let g (j : ℕ) : ℕ :=
      if p ^ j ≤ 2 ^ L then
        min (Nat.log 2 (q ^ j / p ^ j)) (Nat.log 2 (2 ^ L / p ^ j) + 1)
      else 0
    have hstep2 : (dom.image f).sum g = dom.sum (fun rs => g (f rs)) := Finset.sum_image hinj
    have hstep3 : (dom.image f).sum g ≤ (Finset.Icc 1 L).sum g := Finset.sum_le_sum_of_subset hsub
    exact hstep1.trans (hstep2.symm.trans_le hstep3)
  have hdom_sum : dom.sum (fun rs => rs.1) = c * (M * (M + 1) / 2) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← Finset.mul_sum]
    have hs := sum_Icc_one M
    congr 1
    omega
  rw [← hdom_sum]
  exact hsum_ge

-- Helper: bound R = ∏ r ∈ insert q A, r using the known primes < p inside A
private lemma prod_insert_le_low {A low : Finset ℕ} {q : ℕ}
    (hlow_sub : low ⊆ A) (hqA : q ∉ A) (hhi : ∀ r ∈ A, r < q) :
    ∏ r ∈ insert q A, r ≤ (∏ r ∈ low, r) * q ^ (A.card + 1 - low.card) := by
  have hsub : low ⊆ insert q A := hlow_sub.trans (Finset.subset_insert q A)
  have hsplit : ∏ r ∈ insert q A, r = (∏ r ∈ (insert q A) \ low, r) * ∏ r ∈ low, r :=
    (Finset.prod_sdiff hsub).symm
  rw [hsplit, mul_comm]
  apply Nat.mul_le_mul_left
  have hle : ∀ r ∈ (insert q A) \ low, r ≤ q := by
    intro r hr
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hr).1 with rfl | hrA
    · exact le_rfl
    · exact (hhi r hrA).le
  have hcard : ((insert q A) \ low).card = A.card + 1 - low.card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hqA]
  calc ∏ r ∈ (insert q A) \ low, r ≤ ∏ _ ∈ (insert q A) \ low, q := Finset.prod_le_prod' hle
    _ = q ^ ((insert q A) \ low).card := by simp
    _ = q ^ (A.card + 1 - low.card) := by rw [hcard]

-- Finite check helpers for the 21 zero-extra cases + 4 extra cases

private lemma p_le_19_of_card_lt_8 {A : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpA : p ∉ A)
    (h2 : 2 ∈ A) (hlow : ∀ r : ℕ, r.Prime → r < p → r ∈ A) (hA8 : A.card < 8) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have hp_lt20 : p < 20 := by
    by_contra hge
    let P8 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19}
    have hsub : P8 ⊆ A := by
      intro r hr
      simp only [P8, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact hlow _ (by decide) (by omega)
    have hcard : 8 ≤ A.card := (by decide : 8 ≤ P8.card).trans (Finset.card_le_card hsub)
    omega
  have hp_ne2 : p ≠ 2 := fun h => hpA (h ▸ h2)
  interval_cases p
  all_goals first | (exfalso; exact absurd hp (by decide)) | (exfalso; exact hp_ne2 rfl) | simp

private lemma check_3_2_5_small :
    ∀ e2 : ℕ, 1 ≤ e2 → e2 ≤ 10 →
    ∀ e5 : ℕ, 1 ≤ e5 → e5 ≤ 4 →
      let S := 2 ^ e2 * 5 ^ e5
      S < 2048 →
      let L := Nat.log 2 S
      let dS := (e2 + 1) * (e5 + 1)
      let ex := extraExact 3 5 S
      (3 * 2 ^ (L + 1) < 5 * S ∧ L + 2 ≤ dS + ex) ∨
      (1 ≤ L ∧ S ≤ 3 * 2 ^ (L - 1) ∧ 3 * (3 * 2 ^ (L - 1)) < 5 * S ∧ 2 * L ≤ dS + ex) ∨
      (S ≤ 3 * 2 ^ L ∧ 3 * (3 * 2 ^ L) < 5 * S ∧ 2 * (L + 1) ≤ dS + ex) := by
  decide +kernel

private lemma check_5_3_7_small :
    ∀ e2 : ℕ, 1 ≤ e2 → e2 ≤ 18 →
    ∀ e3 : ℕ, 1 ≤ e3 → e3 ≤ 11 →
    ∀ e7 : ℕ, 1 ≤ e7 → e7 ≤ 7 →
      let S := 2 ^ e2 * 3 ^ e3 * 7 ^ e7
      S < 1048576 →
      let L := Nat.log 2 S
      let dS := (e2 + 1) * (e3 + 1) * (e7 + 1)
      let ex := extraExact 5 7 S
      (5 * 2 ^ (L + 1) < 7 * S ∧ L + 2 ≤ dS + ex) ∨
      (1 ≤ L ∧ S ≤ 3 * 2 ^ (L - 1) ∧ 5 * (3 * 2 ^ (L - 1)) < 7 * S ∧ 2 * L ≤ dS + ex) ∨
      (S ≤ 3 * 2 ^ L ∧ 5 * (3 * 2 ^ L) < 7 * S ∧ 2 * (L + 1) ≤ dS + ex) ∨
      (2 ≤ L ∧ S ≤ 5 * 2 ^ (L - 2) ∧ 5 * (5 * 2 ^ (L - 2)) < 7 * S ∧ 2 * (L - 1) ≤ dS + ex) ∨
      (1 ≤ L ∧ S ≤ 5 * 2 ^ (L - 1) ∧ 5 * (5 * 2 ^ (L - 1)) < 7 * S ∧ 2 * L ≤ dS + ex) := by
  decide +kernel

private lemma minZ_bound (R q L : ℕ) :
    ∀ Z : ℕ, 2 ^ L ≤ R * q ^ Z →
      (if R = 0 then 0 else Nat.clog q ((2 ^ L + R - 1) / R)) ≤ Z := by
  intro Z hZ
  by_cases hR : R = 0
  · simp [hR]
  rw [if_neg hR]
  by_cases hq1 : q ≤ 1
  · rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hqpos
    · simp [Nat.clog]
    · have : q = 1 := by omega
      subst this; simp [Nat.clog]
  have hq : 1 < q := by omega
  apply (Nat.clog_le_iff_le_pow hq).mpr
  have hlt : (2 ^ L + R - 1) / R ≤ q ^ Z := by
    have h1 : 2 ^ L + R - 1 < (q ^ Z + 1) * R := by
      have : (q ^ Z + 1) * R = R * q ^ Z + R := by ring
      omega
    have h2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)
    omega
  exact hlt

private lemma check_mid_3_2_5 :
    ∀ L : ℕ, 11 ≤ L → L < 59 →
      max (L + 2) (2 * L) ≤ 2 * (2 + Nat.clog 5 ((2 ^ L + 9) / 10)) + extraLB 3 5 L := by
  decide +kernel

private lemma check_mid_3_2_7 :
    ∀ L : ℕ, 3 ≤ L → L < 23 →
      L + 2 ≤ 2 * (2 + Nat.clog 7 ((2 ^ L + 13) / 14)) + extraLB 3 7 L := by
  decide +kernel

private lemma check_mid_5_3_7 :
    ∀ L : ℕ, 20 ≤ L → L < 103 →
      max (L + 2) (2 * (L + 1)) ≤ 4 * (2 + Nat.clog 7 ((2 ^ L + 41) / 42)) + extraLB 5 7 L := by
  decide +kernel

private lemma check_mid_5_3_ge17 :
    ∀ L : ℕ, 6 ≤ L → L < 39 →
      L + 2 ≤ 4 * (2 + Nat.clog 23 ((2 ^ L + 137) / 138)) + extraLB 5 17 L := by
  decide +kernel

private lemma extraLB_mono_q {p q1 q2 L : ℕ} (hq : q1 ≤ q2) :
    extraLB p q1 L ≤ extraLB p q2 L := by
  unfold extraLB
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact min_le_min_right _ (Nat.log_mono_right (Nat.div_le_div_right (Nat.pow_le_pow_left hq j)))
  · exact le_rfl

private lemma handle_p3 {A : Finset ℕ} {q S : ℕ} (hq : q.Prime) (hpA : 3 ∉ A) (hqA : q ∉ A)
    (hpq : 3 < q) (hqp2 : q < 9) (h2 : 2 ∈ A) (hhi : ∀ r ∈ A, r < q)
    (hS : 0 < S) (heS : S.primeFactors = insert q A) (hA : ∀ r ∈ A, r.Prime) :
    ∃ T : ℕ, S ≤ T ∧ 3 * T < q * S ∧ T.primeFactors ⊆ insert 3 A ∧
      T.divisors.card ≤ S.divisors.card + (extraSet 3 q S).card := by
  have hq57 : q = 5 ∨ q = 7 := by
    interval_cases q
    all_goals first | (exfalso; exact absurd hq (by decide)) | simp
  rcases hq57 with rfl | rfl
  · -- q = 5, so A = {2}
    have hA_eq : A = {2} := by
      ext r; constructor
      · intro hr
        have hrp := hA r hr
        have hr5 := hhi r hr
        have hr3 : r ≠ 3 := fun h => hpA (h ▸ hr)
        have : r = 2 := by
          interval_cases r
          all_goals first | (exfalso; exact absurd hrp (by decide)) | (exfalso; exact hr3 rfl) | rfl
        simp [this]
      · intro hr; rw [Finset.mem_singleton.mp hr]; exact h2
    have hS_pf : S.primeFactors = {2, 5} := by rw [heS, hA_eq]; ext x; simp; tauto
    have hS_ge10 : 10 ≤ S := by
      have hd2 : 2 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hd5 : 5 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hd10 : 10 ∣ S := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd hd2 hd5
      exact Nat.le_of_dvd hS hd10
    set L := Nat.log 2 S
    have hL3 : 3 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    by_cases hL10 : L ≤ 10
    · have hS_lt : S < 2048 := by
        have h1 : S < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
        have h2' : 2 ^ (L + 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
        have h211 : 2 ^ 11 = 2048 := by decide
        omega
      let e2 := S.factorization 2
      let e5 := S.factorization 5
      have hS_eq : S = 2 ^ e2 * 5 ^ e5 := by
        have hprod : S = S.primeFactors.prod (fun r => r ^ S.factorization r) :=
          (Nat.prod_factorization_pow_eq_self hS.ne').symm
        rw [hS_pf, Finset.prod_pair (by decide : (2 : ℕ) ≠ 5)] at hprod
        exact hprod
      have hdS : S.divisors.card = (e2 + 1) * (e5 + 1) := by
        rw [Nat.card_divisors hS.ne', hS_pf, Finset.prod_pair (by decide : (2 : ℕ) ≠ 5)]
      have he2_ge : 1 ≤ e2 := by
        have : 2 ∈ S.factorization.support := by rw [Nat.support_factorization, hS_pf]; simp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
      have he5_ge : 1 ≤ e5 := by
        have : 5 ∈ S.factorization.support := by rw [Nat.support_factorization, hS_pf]; simp
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
      have he2_le : e2 ≤ 10 := by
        by_contra hbig
        have h1 : 2 ^ 11 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2' : 5 ≤ 5 ^ e5 := by
          have : 5 ^ 1 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_ge; simpa using this
        nlinarith
      have he5_le : e5 ≤ 4 := by
        by_contra hbig
        have h1 : 5 ^ 5 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by omega)
        have h2' : 2 ≤ 2 ^ e2 := by
          have : 2 ^ 1 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) he2_ge; simpa using this
        nlinarith
      have hchk := check_3_2_5_small e2 he2_ge he2_le e5 he5_ge he5_le (hS_eq ▸ hS_lt)
      have hex_le := extraExact_le_card Nat.prime_three (by decide) (by decide : 0 < 5) hS
      rw [← hS_eq, ← hdS] at hchk
      rcases hchk with ⟨h1, h2'⟩ | ⟨hL1, h1, h2', h3'⟩ | ⟨h1, h2', h3'⟩
      · refine ⟨2 ^ (L + 1), (Nat.lt_pow_succ_log_self (by decide) S).le, h1,
          primeFactors_two_pow_sub h2 _, ?_⟩
        rw [card_divisors_two_pow]; omega
      · refine ⟨3 * 2 ^ (L - 1), h1, h2',
          primeFactors_prime_mul_two_pow_sub Nat.prime_three h2 (by simp) _, ?_⟩
        rw [card_divisors_prime_mul_two_pow Nat.prime_three (by decide)]
        have : L - 1 + 1 = L := by omega
        rw [this]; omega
      · refine ⟨3 * 2 ^ L, h1, h2',
          primeFactors_prime_mul_two_pow_sub Nat.prime_three h2 (by simp) _, ?_⟩
        rw [card_divisors_prime_mul_two_pow Nat.prime_three (by decide)]; omega
    · obtain ⟨T, hST, hpT, hTpf, hTdiv⟩ :=
        cand_three_halves (p := 3) (q := 5) (S := S) h2 (by simp) (by omega) (by decide)
      refine ⟨T, hST, hpT, hTpf, hTdiv.trans ?_⟩
      have hex_ge : extraLB 3 5 L ≤ (extraSet 3 5 S).card :=
        (extraLB_le_extraExact (by decide) (by decide) hS).trans
          (extraExact_le_card Nat.prime_three (by decide) (by decide) hS)
      by_cases hL59 : L < 59
      · obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux (q := 5) hS (fun r hr => by
          rw [hS_pf] at hr; rcases Finset.mem_insert.mp hr with rfl | hr5
          · decide
          · rw [Finset.mem_singleton.mp hr5]) (by rw [hS_pf]; decide)
        have hR : ∏ r ∈ S.primeFactors, r = 10 := by rw [hS_pf]; decide
        have hk2 : S.primeFactors.card = 2 := by rw [hS_pf]; decide
        rw [hR] at hS_le
        rw [hk2] at hd_ge
        have hZ := minZ_bound 10 5 L Z ((Nat.pow_log_le_self 2 hS.ne').trans hS_le)
        simp only [show (10 : ℕ) ≠ 0 by decide, ↓reduceIte] at hZ
        rw [show 2 ^ L + 10 - 1 = 2 ^ L + 9 from Nat.add_sub_assoc (by decide : 1 ≤ 10) (2 ^ L)] at hZ
        have hmid := check_mid_3_2_5 L (by omega) hL59
        omega
      · have hq := extraLB_quad (p := 3) (q := 5) (c := 2) (w := 4) (L := L)
          (by decide) (by decide) (by decide) (by decide) (by omega)
        dsimp only at hq
        set M := (L - 4) / 5
        have hM_ge : 5 * M + 4 ≤ L ∧ L < 5 * (M + 1) + 4 := by
          have h1 := Nat.div_add_mod (L - 4) 5
          have h2' := Nat.mod_lt (L - 4) (by decide : 0 < 5)
          omega
        have hM11 : 11 ≤ M := by omega
        have h2M : 2 * (M * (M + 1) / 2) = M * (M + 1) := by
          have heven : Even (M * (M + 1)) := Nat.even_mul_succ_self M
          obtain ⟨t, ht⟩ := heven; omega
        have hbig : max (L + 2) (2 * L) ≤ M * (M + 1) := by
          apply max_le <;> nlinarith
        omega
  · -- q = 7, so A = {2} or A = {2, 5}
    by_cases h5A : 5 ∈ A
    · have hA_eq : A = {2, 5} := by
        ext r; constructor
        · intro hr
          have hrp := hA r hr
          have hr7 := hhi r hr
          have hr3 : r ≠ 3 := fun h => hpA (h ▸ hr)
          interval_cases r
          all_goals first | (exfalso; exact absurd hrp (by decide)) | (exfalso; exact hr3 rfl) | simp
        · intro hr
          rcases Finset.mem_insert.mp hr with rfl | hr5
          · exact h2
          · rw [Finset.mem_singleton.mp hr5]; exact h5A
      have hS_pf : S.primeFactors = {2, 5, 7} := by rw [heS, hA_eq]; ext x; simp; tauto
      obtain ⟨hST, hpT, hTpf, hTdiv⟩ := cand_pow2 h2 hS (by decide : 2 * 3 < 7)
      refine ⟨2 ^ (Nat.log 2 S + 1), hST, hpT, hTpf, ?_⟩
      rw [hTdiv]
      have hR : ∏ r ∈ S.primeFactors, r ≤ 70 := by rw [hS_pf]; decide
      have hk3 : S.primeFactors.card = 3 := by rw [hS_pf]; decide
      have hdb := div_bound_offset_pos (q := 7) (Rmax := 70) (k := 3) (B := 1) (C := 2) hS
        (fun r hr => by rw [hS_pf] at hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
        hk3 (by decide) hR (by decide) (by decide)
      omega
    · have hA_eq : A = {2} := by
        ext r; constructor
        · intro hr
          have hrp := hA r hr
          have hr7 := hhi r hr
          have hr3 : r ≠ 3 := fun h => hpA (h ▸ hr)
          have hr5 : r ≠ 5 := fun h => h5A (h ▸ hr)
          interval_cases r
          all_goals first | (exfalso; exact absurd hrp (by decide)) | (exfalso; exact hr3 rfl) | (exfalso; exact hr5 rfl) | simp
        · intro hr; rw [Finset.mem_singleton.mp hr]; exact h2
      have hS_pf : S.primeFactors = {2, 7} := by rw [heS, hA_eq]; ext x; simp; tauto
      have hS_ge14 : 14 ≤ S := by
        have hd2 : 2 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
        have hd7 : 7 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
        exact Nat.le_of_dvd hS ((show Nat.Coprime 2 7 by decide).mul_dvd_of_dvd_of_dvd hd2 hd7)
      obtain ⟨hST, hpT, hTpf, hTdiv⟩ := cand_pow2 h2 hS (by decide : 2 * 3 < 7)
      refine ⟨2 ^ (Nat.log 2 S + 1), hST, hpT, hTpf, ?_⟩
      rw [hTdiv]
      set L := Nat.log 2 S
      have hL3 : 3 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
      have hex_ge : extraLB 3 7 L ≤ (extraSet 3 7 S).card :=
        (extraLB_le_extraExact (by decide) (by decide) hS).trans
          (extraExact_le_card Nat.prime_three (by decide) (by decide) hS)
      by_cases hL23 : L < 23
      · obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux (q := 7) hS (fun r hr => by
          rw [hS_pf] at hr; simp at hr; rcases hr with rfl | rfl <;> decide) (by rw [hS_pf]; decide)
        have hR : ∏ r ∈ S.primeFactors, r = 14 := by rw [hS_pf]; decide
        have hk2 : S.primeFactors.card = 2 := by rw [hS_pf]; decide
        rw [hR] at hS_le; rw [hk2] at hd_ge
        have hZ := minZ_bound 14 7 L Z ((Nat.pow_log_le_self 2 hS.ne').trans hS_le)
        simp only [show (14 : ℕ) ≠ 0 by decide, ↓reduceIte] at hZ
        rw [show 2 ^ L + 14 - 1 = 2 ^ L + 13 from Nat.add_sub_assoc (by decide : 1 ≤ 14) (2 ^ L)] at hZ
        have hmid := check_mid_3_2_7 L hL3 hL23
        omega
      · have hq := extraLB_quad (p := 3) (q := 7) (c := 1) (w := 2) (L := L)
          (by decide) (by decide) (by decide) (by decide) (by omega)
        dsimp only at hq
        set M := (L - 2) / 3
        have hM_b : 3 * M + 2 ≤ L ∧ L < 3 * (M + 1) + 2 := by
          have h1 := Nat.div_add_mod (L - 2) 3
          have h2' := Nat.mod_lt (L - 2) (by decide : 0 < 3)
          omega
        have hM7 : 7 ≤ M := by omega
        have h2M : 2 * (M * (M + 1) / 2) = M * (M + 1) := by
          obtain ⟨t, ht⟩ := Nat.even_mul_succ_self M; omega
        have hbig : 2 * (L + 2) ≤ M * (M + 1) := by nlinarith
        omega

private lemma handle_p5_k3 {A : Finset ℕ} {q S : ℕ} (hq : q.Prime) (hpA : 5 ∉ A) (hqA : q ∉ A)
    (hpq : 5 < q) (hqp2 : q < 25) (h2 : 2 ∈ A) (h3 : 3 ∈ A) (hhi : ∀ r ∈ A, r < q)
    (hS : 0 < S) (heS : S.primeFactors = insert q A) (hA2 : A.card = 2) :
    ∃ T : ℕ, S ≤ T ∧ 5 * T < q * S ∧ T.primeFactors ⊆ insert 5 A ∧
      T.divisors.card ≤ S.divisors.card + (extraSet 5 q S).card := by
  have hA_eq : A = {2, 3} := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ A := by
      intro r hr; simp at hr; rcases hr with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hA2]; decide)).symm
  have hS_pf : S.primeFactors = {2, 3, q} := by rw [heS, hA_eq]; ext x; simp; tauto
  have hq_cases : q = 7 ∨ q = 11 ∨ q = 13 ∨ (17 ≤ q ∧ q ≤ 23) := by
    interval_cases q
    all_goals first | (exfalso; exact absurd hq (by decide)) | omega
  rcases hq_cases with rfl | rfl | rfl | ⟨hq17, hq23⟩
  · -- q = 7
    have hS_ge42 : 42 ≤ S := by
      have hd2 : 2 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hd3 : 3 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hd7 : 7 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hd6 : 6 ∣ S := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hd2 hd3
      exact Nat.le_of_dvd hS ((show Nat.Coprime 6 7 by decide).mul_dvd_of_dvd_of_dvd hd6 hd7)
    set L := Nat.log 2 S
    have hL5 : 5 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    by_cases hL19 : L ≤ 19
    · have hS_lt : S < 1048576 := by
        have h1 : S < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
        have h2' : 2 ^ (L + 1) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
        have h220 : 2 ^ 20 = 1048576 := by decide
        omega
      let e2 := S.factorization 2
      let e3 := S.factorization 3
      let e7 := S.factorization 7
      have hS_eq : S = 2 ^ e2 * 3 ^ e3 * 7 ^ e7 := by
        have hprod : S = S.primeFactors.prod (fun r => r ^ S.factorization r) :=
          (Nat.prod_factorization_pow_eq_self hS.ne').symm
        rw [hS_pf, Finset.prod_insert (by decide), Finset.prod_pair (by decide)] at hprod
        linarith
      have hdS : S.divisors.card = (e2 + 1) * (e3 + 1) * (e7 + 1) := by
        rw [Nat.card_divisors hS.ne', hS_pf, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
        ring
      have he2_ge : 1 ≤ e2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization, hS_pf]; simp))
      have he3_ge : 1 ≤ e3 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization, hS_pf]; simp))
      have he7_ge : 1 ≤ e7 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization, hS_pf]; simp))
      have h3p : 3 ≤ 3 ^ e3 := by have := Nat.pow_le_pow_right (by decide : 0 < 3) he3_ge; simpa using this
      have h7p : 7 ≤ 7 ^ e7 := by have := Nat.pow_le_pow_right (by decide : 0 < 7) he7_ge; simpa using this
      have h2p : 2 ≤ 2 ^ e2 := by have := Nat.pow_le_pow_right (by decide : 0 < 2) he2_ge; simpa using this
      have he2_le : e2 ≤ 18 := by
        by_contra hbig
        have : 2 ^ 19 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 21 ≤ 3 ^ e3 * 7 ^ e7 := Nat.mul_le_mul h3p h7p
        have : 2 ^ 19 * 21 ≤ S := by rw [hS_eq, mul_assoc]; exact Nat.mul_le_mul ‹_› ‹_›
        omega
      have he3_le : e3 ≤ 11 := by
        by_contra hbig
        have : 3 ^ 12 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 14 ≤ 2 ^ e2 * 7 ^ e7 := Nat.mul_le_mul h2p h7p
        have : 3 ^ 12 * 14 ≤ S := by
          rw [hS_eq]; calc 3 ^ 12 * 14 ≤ 3 ^ e3 * (2 ^ e2 * 7 ^ e7) := Nat.mul_le_mul ‹_› ‹_›
            _ = 2 ^ e2 * 3 ^ e3 * 7 ^ e7 := by ring
        omega
      have he7_le : e7 ≤ 7 := by
        by_contra hbig
        have : 7 ^ 8 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 6 ≤ 2 ^ e2 * 3 ^ e3 := Nat.mul_le_mul h2p h3p
        have : 6 * 7 ^ 8 ≤ S := by rw [hS_eq]; exact Nat.mul_le_mul ‹_› ‹_›
        omega
      have hchk := check_5_3_7_small e2 he2_ge he2_le e3 he3_ge he3_le e7 he7_ge he7_le (hS_eq ▸ hS_lt)
      have hex_le := extraExact_le_card (by decide : Nat.Prime 5) (by decide) (by decide : 0 < 7) hS
      rw [← hS_eq, ← hdS] at hchk
      rcases hchk with ⟨h1, h2'⟩ | ⟨hL1, h1, h2', h3'⟩ | ⟨h1, h2', h3'⟩ | ⟨hL2, h1, h2', h3'⟩ | ⟨hL1, h1, h2', h3'⟩
      · refine ⟨2 ^ (L + 1), (Nat.lt_pow_succ_log_self (by decide) S).le, h1,
          primeFactors_two_pow_sub h2 _, ?_⟩
        rw [card_divisors_two_pow]; omega
      · refine ⟨3 * 2 ^ (L - 1), h1, h2',
          primeFactors_prime_mul_two_pow_sub Nat.prime_three h2 (by simp [h3]) _, ?_⟩
        rw [card_divisors_prime_mul_two_pow Nat.prime_three (by decide)]
        have : L - 1 + 1 = L := by omega
        rw [this]; omega
      · refine ⟨3 * 2 ^ L, h1, h2',
          primeFactors_prime_mul_two_pow_sub Nat.prime_three h2 (by simp [h3]) _, ?_⟩
        rw [card_divisors_prime_mul_two_pow Nat.prime_three (by decide)]; omega
      · refine ⟨5 * 2 ^ (L - 2), h1, h2',
          primeFactors_prime_mul_two_pow_sub (by decide) h2 (by simp) _, ?_⟩
        rw [card_divisors_prime_mul_two_pow (by decide) (by decide)]
        have : L - 2 + 1 = L - 1 := by omega
        rw [this]; omega
      · refine ⟨5 * 2 ^ (L - 1), h1, h2',
          primeFactors_prime_mul_two_pow_sub (by decide) h2 (by simp) _, ?_⟩
        rw [card_divisors_prime_mul_two_pow (by decide) (by decide)]
        have : L - 1 + 1 = L := by omega
        rw [this]; omega
    · obtain ⟨T, hST, hpT, hTpf, hTdiv⟩ := cand_dyadic_le19 (by decide) (by decide) hpA (by decide)
        h2 (fun r hr hlt => by interval_cases r <;> first | exact absurd hr (by decide) | exact h2 | exact h3)
        hS heS (by decide)
      have hT_ub : T.divisors.card ≤ max (L + 2) (2 * (L + 1)) := by
        rcases hTdiv with h | h | ⟨h9, _⟩ | ⟨h15, _⟩
        · exact h.trans (le_max_left _ _)
        · exact h.trans (le_max_right _ _)
        · omega
        · omega
      refine ⟨T, hST, hpT, hTpf, hT_ub.trans ?_⟩
      have hex_ge : extraLB 5 7 L ≤ (extraSet 5 7 S).card :=
        (extraLB_le_extraExact (by decide) (by decide) hS).trans
          (extraExact_le_card (by decide) (by decide) (by decide) hS)
      by_cases hL103 : L < 103
      · obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux (q := 7) hS (fun r hr => by
          rw [hS_pf] at hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide) (by rw [hS_pf]; decide)
        have hR : ∏ r ∈ S.primeFactors, r = 42 := by rw [hS_pf]; decide
        have hk3 : S.primeFactors.card = 3 := by rw [hS_pf]; decide
        rw [hR] at hS_le; rw [hk3] at hd_ge
        have hZ := minZ_bound 42 7 L Z ((Nat.pow_log_le_self 2 hS.ne').trans hS_le)
        simp only [show (42 : ℕ) ≠ 0 by decide, ↓reduceIte] at hZ
        rw [show 2 ^ L + 42 - 1 = 2 ^ L + 41 from Nat.add_sub_assoc (by decide : 1 ≤ 42) (2 ^ L)] at hZ
        have hmid := check_mid_5_3_7 L (by omega) hL103
        omega
      · have hq := extraLB_quad (p := 5) (q := 7) (c := 3) (w := 7) (L := L)
          (by decide) (by decide) (by decide) (by decide) (by omega)
        dsimp only at hq
        set M := (L - 7) / 8
        have hM_b : 8 * M + 7 ≤ L ∧ L < 8 * (M + 1) + 7 := by
          have h1 := Nat.div_add_mod (L - 7) 8
          have h2' := Nat.mod_lt (L - 7) (by decide : 0 < 8)
          omega
        have hM12 : 12 ≤ M := by omega
        have h2M : 2 * (M * (M + 1) / 2) = M * (M + 1) := by
          obtain ⟨t, ht⟩ := Nat.even_mul_succ_self M; omega
        have hbig : 2 * max (L + 2) (2 * (L + 1)) ≤ 3 * (M * (M + 1)) := by
          have : max (L + 2) (2 * (L + 1)) ≤ 2 * (L + 1) := max_le (by omega) le_rfl
          nlinarith
        omega
  · -- q = 11: pure offset bound!
    obtain ⟨hST, hpT, hTpf, hTdiv⟩ := cand_pow2 h2 hS (by decide : 2 * 5 < 11)
    refine ⟨2 ^ (Nat.log 2 S + 1), hST, hpT, hTpf, ?_⟩
    rw [hTdiv]
    have hR : ∏ r ∈ S.primeFactors, r ≤ 66 := by rw [hS_pf]; decide
    have hk3 : S.primeFactors.card = 3 := by rw [hS_pf]; decide
    have hdb := div_bound_offset_pos (q := 11) (Rmax := 66) (k := 3) (B := 1) (C := 2) hS
      (fun r hr => by rw [hS_pf] at hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
      hk3 (by decide) hR (by decide) (by decide)
    omega
  · -- q = 13: pure offset bound!
    obtain ⟨hST, hpT, hTpf, hTdiv⟩ := cand_pow2 h2 hS (by decide : 2 * 5 < 13)
    refine ⟨2 ^ (Nat.log 2 S + 1), hST, hpT, hTpf, ?_⟩
    rw [hTdiv]
    have hR : ∏ r ∈ S.primeFactors, r ≤ 78 := by rw [hS_pf]; decide
    have hk3 : S.primeFactors.card = 3 := by rw [hS_pf]; decide
    have hdb := div_bound_offset_pos (q := 13) (Rmax := 78) (k := 3) (B := 1) (C := 2) hS
      (fun r hr => by rw [hS_pf] at hr; simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
      hk3 (by decide) hR (by decide) (by decide)
    omega
  · -- 17 ≤ q ≤ 23
    have hS_ge102 : 102 ≤ S := by
      have hd2 : 2 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hd3 : 3 ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hdq : q ∣ S := Nat.dvd_of_mem_primeFactors (by rw [hS_pf]; simp)
      have hd6 : 6 ∣ S := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hd2 hd3
      have hcop : Nat.Coprime 6 q := by
        have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
        have h3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
        exact h2q.mul_left h3q
      have h6q : 6 * q ∣ S := hcop.mul_dvd_of_dvd_of_dvd hd6 hdq
      have := Nat.le_of_dvd hS h6q
      omega
    obtain ⟨hST, hpT, hTpf, hTdiv⟩ := cand_pow2 h2 hS (by omega : 2 * 5 < q)
    refine ⟨2 ^ (Nat.log 2 S + 1), hST, hpT, hTpf, ?_⟩
    rw [hTdiv]
    set L := Nat.log 2 S
    have hL6 : 6 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    have hex_ge : extraLB 5 17 L ≤ (extraSet 5 q S).card :=
      (extraLB_mono_q hq17).trans
        ((extraLB_le_extraExact (by decide) hq.pos hS).trans
          (extraExact_le_card (by decide) (by decide) hq.pos hS))
    by_cases hL39 : L < 39
    · obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux (q := 23) hS (fun r hr => by
        rw [hS_pf] at hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
        (by rw [hS_pf]; exact Finset.card_pos.mpr ⟨2, by simp⟩)
      have hR : ∏ r ∈ S.primeFactors, r ≤ 138 := by
        rw [hS_pf, Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega : (3 : ℕ) ≠ q)]
        omega
      have hk3 : S.primeFactors.card = 3 := by
        rw [hS_pf, Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega : (3 : ℕ) ≠ q)]
      rw [hk3] at hd_ge
      have hS_le' : 2 ^ L ≤ 138 * 23 ^ Z :=
        (Nat.pow_log_le_self 2 hS.ne').trans (hS_le.trans (Nat.mul_le_mul_right _ hR))
      have hZ := minZ_bound 138 23 L Z hS_le'
      simp only [show (138 : ℕ) ≠ 0 by decide, ↓reduceIte] at hZ
      rw [show 2 ^ L + 138 - 1 = 2 ^ L + 137 from Nat.add_sub_assoc (by decide : 1 ≤ 138) (2 ^ L)] at hZ
      have hmid := check_mid_5_3_ge17 L hL6 hL39
      omega
    · have hq' := extraLB_quad (p := 5) (q := 17) (c := 1) (w := 3) (L := L)
        (by decide) (by decide) (by decide) (by decide) (by omega)
      dsimp only at hq'
      set M := (L - 3) / 4
      have hM_b : 4 * M + 3 ≤ L ∧ L < 4 * (M + 1) + 3 := by
        have h1 := Nat.div_add_mod (L - 3) 4
        have h2' := Nat.mod_lt (L - 3) (by decide : 0 < 4)
        omega
      have hM9 : 9 ≤ M := by omega
      have h2M : 2 * (M * (M + 1) / 2) = M * (M + 1) := by
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self M; omega
      have hbig : 2 * (L + 2) ≤ M * (M + 1) := by nlinarith
      omega

-- Uniform zero-extra dispatcher for ALL remaining (p, k) pairs in H2!
private lemma zero_extra_regime1 :
    ∀ idx : Fin 20,
      let (p, prod_low, pi_low, k) :=
        (#[ (5,6,2,4), (5,6,2,5), (5,6,2,6), (5,6,2,7), (5,6,2,8),
            (7,30,3,4), (7,30,3,5), (7,30,3,6), (7,30,3,7), (7,30,3,8),
            (11,210,4,5), (11,210,4,6), (11,210,4,7), (11,210,4,8),
            (13,2310,5,6), (13,2310,5,7), (13,2310,5,8),
            (17,30030,6,7), (17,30030,6,8),
            (19,510510,7,8) ] : Array (ℕ × ℕ × ℕ × ℕ))[idx]
      let q1 := p * p - 1
      let R1 := prod_low * q1 ^ (k - pi_low)
      2 ^ 2 * R1 ^ 1 < 2 ^ (2 ^ k + 1) ∧ q1 ^ 1 ≤ 2 ^ (2 ^ (k - 1)) := by
  decide +kernel

private lemma zero_extra_regime2 :
    ∀ idx : Fin 20,
      let (p, prod_low, pi_low, k) :=
        (#[ (5,6,2,4), (5,6,2,5), (5,6,2,6), (5,6,2,7), (5,6,2,8),
            (7,30,3,4), (7,30,3,5), (7,30,3,6), (7,30,3,7), (7,30,3,8),
            (11,210,4,5), (11,210,4,6), (11,210,4,7), (11,210,4,8),
            (13,2310,5,6), (13,2310,5,7), (13,2310,5,8),
            (17,30030,6,7), (17,30030,6,8),
            (19,510510,7,8) ] : Array (ℕ × ℕ × ℕ × ℕ))[idx]
      5 ≤ k →
      let q2 := 2 * p
      let R2 := prod_low * q2 ^ (k - pi_low)
      2 ^ 2 * R2 ^ 1 < 2 ^ (2 ^ k + 1) ∧ q2 ^ 1 ≤ 2 ^ (2 ^ (k - 1)) ∧
      R2 ^ 2 < 2 ^ (2 ^ k + 1) ∧ q2 ^ 2 ≤ 2 ^ (2 ^ (k - 1)) := by
  decide +kernel

private lemma zero_extra_regime3 :
    ∀ idx : Fin 20,
      let (p, prod_low, pi_low, k) :=
        (#[ (5,6,2,4), (5,6,2,5), (5,6,2,6), (5,6,2,7), (5,6,2,8),
            (7,30,3,4), (7,30,3,5), (7,30,3,6), (7,30,3,7), (7,30,3,8),
            (11,210,4,5), (11,210,4,6), (11,210,4,7), (11,210,4,8),
            (13,2310,5,6), (13,2310,5,7), (13,2310,5,8),
            (17,30030,6,7), (17,30030,6,8),
            (19,510510,7,8) ] : Array (ℕ × ℕ × ℕ × ℕ))[idx]
      5 ≤ k →
      let q3 := (3 * p) / 2
      let R3 := prod_low * q3 ^ (k - pi_low)
      2 ^ 2 * R3 ^ 1 < 2 ^ (2 ^ k + 1) ∧ q3 ^ 1 ≤ 2 ^ (2 ^ (k - 1)) ∧
      2 ^ 2 * R3 ^ 2 < 2 ^ (2 ^ k + 1) ∧ q3 ^ 2 ≤ 2 ^ (2 ^ (k - 1)) ∧
      (9 ≤ p → R3 ^ 3 < 2 ^ (2 ^ k + 3 + 1) ∧ q3 ^ 3 ≤ 2 ^ (2 ^ (k - 1))) ∧
      (15 ≤ p → R3 ^ 4 < 2 ^ (2 ^ k + 4 + 1) ∧ q3 ^ 4 ≤ 2 ^ (2 ^ (k - 1))) := by
  decide +kernel

private lemma dispatch_zero_extra {A : Finset ℕ} {p q S prod_low pi_low k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpA : p ∉ A) (hqA : q ∉ A) (hpq : p < q) (hqp2 : q < p ^ 2)
    (h2 : 2 ∈ A) (h3 : 3 ∈ insert p A) (hlow : ∀ r : ℕ, r.Prime → r < p → r ∈ A)
    (hhi : ∀ r ∈ A, r < q) (hS : 0 < S) (heS : S.primeFactors = insert q A)
    (hk_eq : S.primeFactors.card = k) (hk_pos : 0 < k) (hp19 : p ≤ 19)
    (hR : ∏ r ∈ S.primeFactors, r ≤ prod_low * q ^ (k - pi_low))
    (hreg1 : 2 ^ 2 * (prod_low * (p * p - 1) ^ (k - pi_low)) ^ 1 < 2 ^ (2 ^ k + 1) ∧
             (p * p - 1) ^ 1 ≤ 2 ^ (2 ^ (k - 1)))
    (hreg2 : (3 * p < 2 * q ∧ q ≤ 2 * p) →
             (2 ^ 2 * (prod_low * q ^ (k - pi_low)) ^ 1 < 2 ^ (2 ^ k + 1) ∧
              q ^ 1 ≤ 2 ^ (2 ^ (k - 1)) ∧
              (prod_low * q ^ (k - pi_low)) ^ 2 < 2 ^ (2 ^ k + 1) ∧
              q ^ 2 ≤ 2 ^ (2 ^ (k - 1))) ∨
             (p = 7 ∧ k = 4 ∧ q = 13 ∧ prod_low = 30 ∧ pi_low = 3))
    (hreg3 : (2 * q ≤ 3 * p) →
             2 ^ 2 * (prod_low * ((3 * p) / 2) ^ (k - pi_low)) ^ 1 < 2 ^ (2 ^ k + 1) ∧
             ((3 * p) / 2) ^ 1 ≤ 2 ^ (2 ^ (k - 1)) ∧
             2 ^ 2 * (prod_low * ((3 * p) / 2) ^ (k - pi_low)) ^ 2 < 2 ^ (2 ^ k + 1) ∧
             ((3 * p) / 2) ^ 2 ≤ 2 ^ (2 ^ (k - 1)) ∧
             (9 ≤ p → (prod_low * ((3 * p) / 2) ^ (k - pi_low)) ^ 3 < 2 ^ (2 ^ k + 3 + 1) ∧
                      ((3 * p) / 2) ^ 3 ≤ 2 ^ (2 ^ (k - 1))) ∧
             (15 ≤ p → (prod_low * ((3 * p) / 2) ^ (k - pi_low)) ^ 4 < 2 ^ (2 ^ k + 4 + 1) ∧
                       ((3 * p) / 2) ^ 4 ≤ 2 ^ (2 ^ (k - 1)))) :
    ∃ T : ℕ, S ≤ T ∧ p * T < q * S ∧ T.primeFactors ⊆ insert p A ∧
      T.divisors.card ≤ S.divisors.card := by
  have hS_max : ∀ r ∈ S.primeFactors, r ≤ q := by
    intro r hr; rw [heS] at hr
    rcases Finset.mem_insert.mp hr with rfl | hrA
    · exact le_rfl
    · exact (hhi r hrA).le
  have hS_ge2 : 2 ≤ S := Nat.le_of_dvd hS (Nat.dvd_of_mem_primeFactors (by rw [heS]; simp [h2]))
  by_cases h1 : 2 * p < q
  · obtain ⟨hST, hpT, hTpf, hTdiv⟩ := cand_pow2 h2 hS h1
    refine ⟨2 ^ (Nat.log 2 S + 1), hST, hpT, hTpf, ?_⟩
    rw [hTdiv]
    have hq_le : q ≤ p * p - 1 := by
      have : p ^ 2 = p * p := by ring
      omega
    have hR1 : ∏ r ∈ S.primeFactors, r ≤ prod_low * (p * p - 1) ^ (k - pi_low) :=
      hR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_le _))
    have hdb := div_bound_offset_pos (q := p * p - 1) (B := 1) (C := 2) hS
      (fun r hr => (hS_max r hr).trans hq_le) hk_eq hk_pos hR1 hreg1.1 hreg1.2
    simpa using hdb
  · by_cases h2' : 3 * p < 2 * q
    · obtain ⟨T, hST, hpT, hTpf, hTdiv⟩ := cand_three_halves h2 h3 hS_ge2 h2'
      refine ⟨T, hST, hpT, hTpf, hTdiv.trans (max_le ?_ ?_)⟩
      · rcases hreg2 ⟨h2', by omega⟩ with ⟨hb1, hs1, _, _⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
        · simpa using div_bound_offset_pos (B := 1) (C := 2) hS hS_max hk_eq hk_pos hR hb1 hs1
        · obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux hS hS_max (by omega)
          rw [hk_eq] at hd_ge
          have hR390 : ∏ r ∈ S.primeFactors, r ≤ 390 := by simpa using hR
          have hlt : 2 ^ Nat.log 2 S < 2 ^ (9 + 4 * Z) := by
            calc 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 hS.ne'
              _ ≤ 390 * 13 ^ Z := hS_le.trans (Nat.mul_le_mul_right _ hR390)
              _ < 2 ^ 9 * (2 ^ 4) ^ Z := by
                  have h13 : 13 ^ Z ≤ (2 ^ 4) ^ Z := Nat.pow_le_pow_left (by decide) Z
                  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h13)
                    (Nat.mul_lt_mul_of_pos_right (by decide : 390 < 2 ^ 9) (by positivity))
              _ = 2 ^ (9 + 4 * Z) := by rw [pow_add, pow_mul]
          have hL_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
          omega
      · rcases hreg2 ⟨h2', by omega⟩ with ⟨_, _, hb2, hs2⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
        · simpa using div_bound_offset_pos (B := 2) (C := 0) hS hS_max hk_eq hk_pos hR (by simpa using hb2) hs2
        · obtain ⟨Z, hS_le, hd_ge⟩ := size_bounds_aux hS hS_max (by omega)
          rw [hk_eq] at hd_ge
          have hR390 : ∏ r ∈ S.primeFactors, r ≤ 390 := by simpa using hR
          have hlt : 2 ^ Nat.log 2 S < 2 ^ (9 + 4 * Z) := by
            calc 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 hS.ne'
              _ ≤ 390 * 13 ^ Z := hS_le.trans (Nat.mul_le_mul_right _ hR390)
              _ < 2 ^ 9 * (2 ^ 4) ^ Z := by
                  have h13 : 13 ^ Z ≤ (2 ^ 4) ^ Z := Nat.pow_le_pow_left (by decide) Z
                  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h13)
                    (Nat.mul_lt_mul_of_pos_right (by decide : 390 < 2 ^ 9) (by positivity))
              _ = 2 ^ (9 + 4 * Z) := by rw [pow_add, pow_mul]
          have hL_lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
          omega
    · have hq3_cond : 2 * q ≤ 3 * p := by omega
      have hreg3' := hreg3 hq3_cond
      have hq_le : q ≤ (3 * p) / 2 := by omega
      have hR3 : ∏ r ∈ S.primeFactors, r ≤ prod_low * ((3 * p) / 2) ^ (k - pi_low) :=
        hR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_le _))
      have hS_max3 : ∀ r ∈ S.primeFactors, r ≤ (3 * p) / 2 := fun r hr => (hS_max r hr).trans hq_le
      obtain ⟨T, hST, hpT, hTpf, hTdiv⟩ := cand_dyadic_le19 hp hq hpA hpq h2 hlow hS heS hp19
      refine ⟨T, hST, hpT, hTpf, ?_⟩
      rcases hTdiv with h | h | ⟨hp9, h⟩ | ⟨hp15, h⟩
      · have hdb := div_bound_offset_pos (q := (3 * p) / 2) (B := 1) (C := 2)
          hS hS_max3 hk_eq hk_pos hR3 hreg3'.1 hreg3'.2.1
        have hdb' : Nat.log 2 S + 2 ≤ S.divisors.card := by simpa using hdb
        exact h.trans hdb'
      · have hdb := div_bound_offset_pos (q := (3 * p) / 2) (B := 2) (C := 2)
          hS hS_max3 hk_eq hk_pos hR3 hreg3'.2.2.1 hreg3'.2.2.2.1
        omega
      · exact h.trans (div_bound_offset_neg (q := (3 * p) / 2) (B := 3)
          hS hS_max3 hk_eq hk_pos hR3 (hreg3'.2.2.2.2.1 hp9).1 (hreg3'.2.2.2.2.1 hp9).2)
      · exact h.trans (div_bound_offset_neg (q := (3 * p) / 2) (B := 4)
          hS hS_max3 hk_eq hk_pos hR3 (hreg3'.2.2.2.2.2 hp15).1 (hreg3'.2.2.2.2.2 hp15).2)

private lemma reg2_mono {prod_low pi_low k q1 q2 : ℕ} (hq : q1 ≤ q2)
    (h : 2 ^ 2 * (prod_low * q2 ^ (k - pi_low)) ^ 1 < 2 ^ (2 ^ k + 1) ∧
         q2 ^ 1 ≤ 2 ^ (2 ^ (k - 1)) ∧
         (prod_low * q2 ^ (k - pi_low)) ^ 2 < 2 ^ (2 ^ k + 1) ∧
         q2 ^ 2 ≤ 2 ^ (2 ^ (k - 1))) :
    2 ^ 2 * (prod_low * q1 ^ (k - pi_low)) ^ 1 < 2 ^ (2 ^ k + 1) ∧
    q1 ^ 1 ≤ 2 ^ (2 ^ (k - 1)) ∧
    (prod_low * q1 ^ (k - pi_low)) ^ 2 < 2 ^ (2 ^ k + 1) ∧
    q1 ^ 2 ≤ 2 ^ (2 ^ (k - 1)) := by
  have hR : prod_low * q1 ^ (k - pi_low) ≤ prod_low * q2 ^ (k - pi_low) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR 1)) h.1,
    (Nat.pow_le_pow_left hq 1).trans h.2.1,
    lt_of_le_of_lt (Nat.pow_le_pow_left hR 2) h.2.2.1,
    (Nat.pow_le_pow_left hq 2).trans h.2.2.2⟩

theorem solve_H2 : OMA.R_oeis_a360589_R1_H2_R1.H2 := by
  intro A p q S hp hq hA hpA hqA hpq hqp2 h2 hlow hhi hS heS hA8
  have hk_eq : S.primeFactors.card = A.card + 1 := by
    rw [heS, Finset.card_insert_of_notMem hqA]
  set k := A.card + 1
  have hk_le8 : k ≤ 8 := by omega
  have h3_in : 3 ∈ insert p A := by
    by_cases hp3 : p = 3
    · simp [hp3]
    · have hp2 : p ≠ 2 := fun h => hpA (h ▸ h2)
      have := hp.two_le
      exact Finset.mem_insert_of_mem (hlow 3 Nat.prime_three (by omega))
  have hR_low : ∀ (low : Finset ℕ), (∀ r ∈ low, r.Prime ∧ r < p) →
      ∏ r ∈ S.primeFactors, r ≤ (∏ r ∈ low, r) * q ^ (k - low.card) := by
    intro low hlow'
    rw [heS]
    exact prod_insert_le_low (fun r hr => hlow r (hlow' r hr).1 (hlow' r hr).2) hqA hhi
  have hcard_ge : ∀ (low : Finset ℕ), (∀ r ∈ low, r.Prime ∧ r < p) → low.card + 1 ≤ k := by
    intro low hlow'
    have hsub : low ⊆ A := fun r hr => hlow r (hlow' r hr).1 (hlow' r hr).2
    have := Finset.card_le_card hsub
    omega
  rcases p_le_19_of_card_lt_8 hp hpA h2 hlow hA8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact handle_p3 hq hpA hqA hpq hqp2 h2 hhi hS heS hA
  · -- p = 5
    have hlow_sub : ∀ r ∈ ({2, 3} : Finset ℕ), r.Prime ∧ r < 5 := by decide
    have hk_ge3 : 3 ≤ k := hcard_ge {2, 3} hlow_sub
    have hR := hR_low {2, 3} hlow_sub
    simp only [show ∏ r ∈ ({2, 3} : Finset ℕ), r = 6 by decide,
      show ({2, 3} : Finset ℕ).card = 2 by decide] at hR
    by_cases hk3 : k = 3
    · exact handle_p5_k3 hq hpA hqA hpq hqp2 h2 (hlow 3 Nat.prime_three (by decide))
        hhi hS heS (by omega)
    · have hzero : ∃ T : ℕ, S ≤ T ∧ 5 * T < q * S ∧ T.primeFactors ⊆ insert 5 A ∧
          T.divisors.card ≤ S.divisors.card := by
        have hk4 : 4 ≤ k := by omega
        have hA_card : A.card + 1 = k := rfl
        interval_cases k
        · have hq11 : 10 < q := by
            by_contra hle
            have hq7 : q = 7 := by
              interval_cases q
              all_goals first | (exfalso; exact absurd hq (by decide)) | rfl
            have hsub : A ⊆ {2, 3} := by
              intro r hr
              have hrp := hA r hr
              have hr7 : r < 7 := hq7 ▸ hhi r hr
              have hr5 : r ≠ 5 := fun h => hpA (h ▸ hr)
              interval_cases r
              all_goals first | (exfalso; exact absurd hrp (by decide)) | (exfalso; exact hr5 rfl) | simp
            have hcard := Finset.card_le_card hsub
            simp only [show ({2, 3} : Finset ℕ).card = 2 by decide] at hcard
            omega
          exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
            (zero_extra_regime1 ⟨0, by decide⟩) (fun h => by omega) (fun h => by omega)
        · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
            (zero_extra_regime1 ⟨1, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨1, by decide⟩ (by decide))))
            (fun _ => zero_extra_regime3 ⟨1, by decide⟩ (by decide))
        · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
            (zero_extra_regime1 ⟨2, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨2, by decide⟩ (by decide))))
            (fun _ => zero_extra_regime3 ⟨2, by decide⟩ (by decide))
        · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
            (zero_extra_regime1 ⟨3, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨3, by decide⟩ (by decide))))
            (fun _ => zero_extra_regime3 ⟨3, by decide⟩ (by decide))
        · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
            (zero_extra_regime1 ⟨4, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨4, by decide⟩ (by decide))))
            (fun _ => zero_extra_regime3 ⟨4, by decide⟩ (by decide))
      obtain ⟨T, h1, h2', h3', h4⟩ := hzero
      exact ⟨T, h1, h2', h3', h4.trans (Nat.le_add_right _ _)⟩
  · -- p = 7
    have hlow_sub : ∀ r ∈ ({2, 3, 5} : Finset ℕ), r.Prime ∧ r < 7 := by decide
    have hk_ge4 : 4 ≤ k := hcard_ge {2, 3, 5} hlow_sub
    have hR := hR_low {2, 3, 5} hlow_sub
    simp only [show ∏ r ∈ ({2, 3, 5} : Finset ℕ), r = 30 by decide,
      show ({2, 3, 5} : Finset ℕ).card = 3 by decide] at hR
    have hzero : ∃ T : ℕ, S ≤ T ∧ 7 * T < q * S ∧ T.primeFactors ⊆ insert 7 A ∧
        T.divisors.card ≤ S.divisors.card := by
      interval_cases k
      · refine dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨5, by decide⟩) ?_ ?_
        · intro ⟨hlo, hhi'⟩
          have hq1113 : q = 11 ∨ q = 13 := by
            interval_cases q
            all_goals first | (exfalso; exact absurd hq (by decide)) | omega
          rcases hq1113 with rfl | rfl
          · left; decide
          · right; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · intro hq10
          exfalso
          have : q ≤ 10 := by omega
          interval_cases q
          all_goals exact absurd hq (by decide)
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨6, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨6, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨6, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨7, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨7, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨7, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨8, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨8, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨8, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨9, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨9, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨9, by decide⟩ (by decide))
    obtain ⟨T, h1, h2', h3', h4⟩ := hzero
    exact ⟨T, h1, h2', h3', h4.trans (Nat.le_add_right _ _)⟩
  · -- p = 11
    have hlow_sub : ∀ r ∈ ({2, 3, 5, 7} : Finset ℕ), r.Prime ∧ r < 11 := by decide
    have hk_ge5 : 5 ≤ k := hcard_ge {2, 3, 5, 7} hlow_sub
    have hR := hR_low {2, 3, 5, 7} hlow_sub
    simp only [show ∏ r ∈ ({2, 3, 5, 7} : Finset ℕ), r = 210 by decide,
      show ({2, 3, 5, 7} : Finset ℕ).card = 4 by decide] at hR
    have hzero : ∃ T : ℕ, S ≤ T ∧ 11 * T < q * S ∧ T.primeFactors ⊆ insert 11 A ∧
        T.divisors.card ≤ S.divisors.card := by
      interval_cases k
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨10, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨10, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨10, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨11, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨11, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨11, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨12, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨12, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨12, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨13, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨13, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨13, by decide⟩ (by decide))
    obtain ⟨T, h1, h2', h3', h4⟩ := hzero
    exact ⟨T, h1, h2', h3', h4.trans (Nat.le_add_right _ _)⟩
  · -- p = 13
    have hlow_sub : ∀ r ∈ ({2, 3, 5, 7, 11} : Finset ℕ), r.Prime ∧ r < 13 := by decide
    have hk_ge6 : 6 ≤ k := hcard_ge {2, 3, 5, 7, 11} hlow_sub
    have hR := hR_low {2, 3, 5, 7, 11} hlow_sub
    simp only [show ∏ r ∈ ({2, 3, 5, 7, 11} : Finset ℕ), r = 2310 by decide,
      show ({2, 3, 5, 7, 11} : Finset ℕ).card = 5 by decide] at hR
    have hzero : ∃ T : ℕ, S ≤ T ∧ 13 * T < q * S ∧ T.primeFactors ⊆ insert 13 A ∧
        T.divisors.card ≤ S.divisors.card := by
      interval_cases k
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨14, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨14, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨14, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨15, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨15, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨15, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨16, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨16, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨16, by decide⟩ (by decide))
    obtain ⟨T, h1, h2', h3', h4⟩ := hzero
    exact ⟨T, h1, h2', h3', h4.trans (Nat.le_add_right _ _)⟩
  · -- p = 17
    have hlow_sub : ∀ r ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), r.Prime ∧ r < 17 := by decide
    have hk_ge7 : 7 ≤ k := hcard_ge {2, 3, 5, 7, 11, 13} hlow_sub
    have hR := hR_low {2, 3, 5, 7, 11, 13} hlow_sub
    simp only [show ∏ r ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), r = 30030 by decide,
      show ({2, 3, 5, 7, 11, 13} : Finset ℕ).card = 6 by decide] at hR
    have hzero : ∃ T : ℕ, S ≤ T ∧ 17 * T < q * S ∧ T.primeFactors ⊆ insert 17 A ∧
        T.divisors.card ≤ S.divisors.card := by
      interval_cases k
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨17, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨17, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨17, by decide⟩ (by decide))
      · exact dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
          (zero_extra_regime1 ⟨18, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨18, by decide⟩ (by decide))))
          (fun _ => zero_extra_regime3 ⟨18, by decide⟩ (by decide))
    obtain ⟨T, h1, h2', h3', h4⟩ := hzero
    exact ⟨T, h1, h2', h3', h4.trans (Nat.le_add_right _ _)⟩
  · -- p = 19
    have hlow_sub : ∀ r ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), r.Prime ∧ r < 19 := by decide
    have hk_ge8 : 8 ≤ k := hcard_ge {2, 3, 5, 7, 11, 13, 17} hlow_sub
    have hR := hR_low {2, 3, 5, 7, 11, 13, 17} hlow_sub
    simp only [show ∏ r ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), r = 510510 by decide,
      show ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ).card = 7 by decide] at hR
    have hk8 : k = 8 := by omega
    rw [hk8] at hk_eq hR
    have hzero := dispatch_zero_extra hp hq hpA hqA hpq hqp2 h2 h3_in hlow hhi hS heS hk_eq (by omega) (by decide) hR
      (zero_extra_regime1 ⟨19, by decide⟩) (fun h => Or.inl (reg2_mono h.2 (zero_extra_regime2 ⟨19, by decide⟩ (by decide))))
      (fun _ => zero_extra_regime3 ⟨19, by decide⟩ (by decide))
    obtain ⟨T, h1, h2', h3', h4⟩ := hzero
    exact ⟨T, h1, h2', h3', h4.trans (Nat.le_add_right _ _)⟩

end A360589H2

theorem OMA.solution : OMA.R_oeis_a360589_R1_H2_R1.H2 := A360589H2.solve_H2
