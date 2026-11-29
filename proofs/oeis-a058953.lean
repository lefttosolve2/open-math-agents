import OMAStatements.S_oeis_a058953

namespace OMA_oeis_a058953_Proof

open OMA.S_oeis_a058953

private def omegaAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, d =>
      if n ≤ 1 then 0
      else if d * d > n then 1
      else if n % d = 0 then 1 + omegaAux fuel (n / d) d
      else omegaAux fuel n (d + 1)

private lemma omegaAux_eq : ∀ fuel n d : ℕ, n + (n - d) ≤ fuel → 2 ≤ d →
    (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ n) →
    omegaAux fuel n d = (Nat.primeFactorsList n).length
  | 0, n, d, hfuel, hd, _ => by
      have : n = 0 := by omega
      subst this; simp [omegaAux]
  | fuel + 1, n, d, hfuel, hd, hnodvd => by
      rw [omegaAux]
      by_cases hn1 : n ≤ 1
      · simp only [hn1, ↓reduceIte]
        rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp
      · simp only [hn1, ↓reduceIte]
        have hn2 : 2 ≤ n := by omega
        by_cases hgt : d * d > n
        · simp only [hgt, ↓reduceIte]
          have hp : n.Prime := by
            rw [Nat.prime_def_lt']
            refine ⟨hn2, fun m hm2 hmn hm_dvd => ?_⟩
            have hmd : d ≤ m := by
              by_contra hlt
              exact hnodvd m hm2 (by omega) hm_dvd
            obtain ⟨q, hq⟩ := hm_dvd
            have hq2 : 2 ≤ q := by
              rcases show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega with rfl | rfl | hq2
              · simp at hq; omega
              · simp at hq; omega
              · exact hq2
            have hq_lt : q < d := by nlinarith
            exact hnodvd q hq2 hq_lt ⟨m, by rw [hq, mul_comm]⟩
          rw [Nat.primeFactorsList_prime hp, List.length_singleton]
        · simp only [hgt, ↓reduceIte]
          have hle_dd : d * d ≤ n := by omega
          have hd_lt_n : d < n := by nlinarith
          by_cases hdvd : n % d = 0
          · simp only [hdvd, ↓reduceIte]
            have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
            have hd_prime : d.Prime := by
              rw [Nat.prime_def_lt']
              refine ⟨hd, fun m hm2 hmd hm_dvd => hnodvd m hm2 hmd (hm_dvd.trans hd_dvd)⟩
            have hq_lt_n : n / d < n := Nat.div_lt_self (by omega) hd
            have hfuel' : n / d + (n / d - d) ≤ fuel := by omega
            have hq_nodvd : ∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ (n / d) := fun k hk2 hkd hkdvd =>
              hnodvd k hk2 hkd (hkdvd.trans (Nat.div_dvd_of_dvd hd_dvd))
            have ih := omegaAux_eq fuel (n / d) d hfuel' hd hq_nodvd
            have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
            have hperm := Nat.perm_primeFactorsList_mul hd_prime.ne_zero
              (Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)).ne'
            rw [hn_eq] at hperm
            rw [ih, hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hd_prime,
              List.length_singleton]
          · simp only [hdvd, ↓reduceIte]
            have hfuel' : n + (n - (d + 1)) ≤ fuel := by omega
            have hnodvd' : ∀ k : ℕ, 2 ≤ k → k < d + 1 → ¬ k ∣ n := by
              intro k hk2 hk1 hkdvd
              by_cases hkd : k = d
              · subst hkd; exact hdvd (Nat.mod_eq_zero_of_dvd hkdvd)
              · exact hnodvd k hk2 (by omega) hkdvd
            exact omegaAux_eq fuel n (d + 1) hfuel' (by omega) hnodvd'

private lemma omegaAux_spec (n : ℕ) : omegaAux (2 * n) n 2 = (Nat.primeFactorsList n).length :=
  omegaAux_eq (2 * n) n 2 (by omega) le_rfl (fun _ _ _ => by omega)

private def split2Aux : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
      if n % 2 = 0 then
        let p := split2Aux fuel (n / 2)
        (p.1 + 1, p.2)
      else (0, n)

private def split2 (n : ℕ) : ℕ × ℕ := split2Aux n n

private lemma split2Aux_spec : ∀ fuel n : ℕ, 1 ≤ n → n ≤ fuel →
    (split2Aux fuel n).2 % 2 = 1 ∧ n = (split2Aux fuel n).2 * 2 ^ (split2Aux fuel n).1 ∧
    (Nat.primeFactorsList n).length =
      (Nat.primeFactorsList (split2Aux fuel n).2).length + (split2Aux fuel n).1
  | 0, n, hn, hfuel => by omega
  | fuel + 1, n, hn, hfuel => by
      rw [split2Aux]
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hhalf_ge : 1 ≤ n / 2 := by omega
        have hhalf_le : n / 2 ≤ fuel := by omega
        obtain ⟨hodd, heq, hlen⟩ := split2Aux_spec fuel (n / 2) hhalf_ge hhalf_le
        refine ⟨hodd, ?_, ?_⟩
        · have hn_eq : n = 2 * (n / 2) := by omega
          calc n = 2 * (n / 2) := hn_eq
            _ = 2 * ((split2Aux fuel (n / 2)).2 * 2 ^ (split2Aux fuel (n / 2)).1) := by rw [← heq]
            _ = (split2Aux fuel (n / 2)).2 * 2 ^ ((split2Aux fuel (n / 2)).1 + 1) := by ring
        · have hn_eq : n = 2 * (n / 2) := by omega
          have hperm := Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ≠ 0) (by omega : n / 2 ≠ 0)
          rw [← hn_eq] at hperm
          have h2 : (Nat.primeFactorsList 2).length = 1 := by
            rw [Nat.primeFactorsList_prime Nat.prime_two, List.length_singleton]
          rw [hperm.length_eq, List.length_append, h2, hlen]
          omega
      · simp only [heven, ↓reduceIte]
        refine ⟨by omega, by simp, by simp⟩

private lemma split2_spec (n : ℕ) (hn : 1 ≤ n) :
    (split2 n).2 % 2 = 1 ∧ n = (split2 n).2 * 2 ^ (split2 n).1 ∧
    (Nat.primeFactorsList n).length = (Nat.primeFactorsList (split2 n).2).length + (split2 n).1 :=
  split2Aux_spec n n hn le_rfl

private lemma bigomega_mul_pow2 (r a : ℕ) (hr : 1 ≤ r) :
    (Nat.primeFactorsList (r * 2 ^ a)).length = (Nat.primeFactorsList r).length + a := by
  induction a with
  | zero => simp
  | succ a ih =>
      have hne : r * 2 ^ a ≠ 0 := by positivity
      have hperm := Nat.perm_primeFactorsList_mul hne (by decide : (2 : ℕ) ≠ 0)
      have heq : r * 2 ^ (a + 1) = (r * 2 ^ a) * 2 := by ring
      have h2 : (Nat.primeFactorsList 2).length = 1 := by
        rw [Nat.primeFactorsList_prime Nat.prime_two, List.length_singleton]
      rw [heq, hperm.length_eq, List.length_append, ih, h2]
      omega

private lemma odd_pow3_le (r : ℕ) (hodd : r % 2 = 1) :
    3 ^ (Nat.primeFactorsList r).length ≤ r := by
  have hr0 : r ≠ 0 := by omega
  have hprod : (Nat.primeFactorsList r).prod = r := Nat.prod_primeFactorsList hr0
  have hge3 : ∀ q ∈ Nat.primeFactorsList r, 3 ≤ q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqdvd : q ∣ r := Nat.dvd_of_mem_primeFactorsList hq
    have hq2 : q ≠ 2 := by
      intro h2
      subst h2
      omega
    have := hqp.two_le
    omega
  have hpow : ∀ L : List ℕ, (∀ q ∈ L, 3 ≤ q) → 3 ^ L.length ≤ L.prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons a t ih =>
        have ha3 : 3 ≤ a := hL a (by simp)
        have ht : 3 ^ t.length ≤ t.prod := ih (fun q hq => hL q (by simp [hq]))
        simp only [List.length_cons, List.prod_cons, pow_succ]
        calc 3 ^ t.length * 3 = 3 * 3 ^ t.length := by ring
          _ ≤ a * 3 ^ t.length := Nat.mul_le_mul_right _ ha3
          _ ≤ a * t.prod := Nat.mul_le_mul_left _ ht
  calc 3 ^ (Nat.primeFactorsList r).length
      ≤ (Nat.primeFactorsList r).prod := hpow (Nat.primeFactorsList r) hge3
    _ = r := hprod

private lemma pow3_gt_41_pow2 (t : ℕ) (ht : 8 ≤ t) : 41 * 2 ^ t < 2 * 3 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases ht8 : t = 7
      · subst ht8; decide
      · have ih' := ih (by omega)
        have hpos : 0 < 3 ^ t := by positivity
        calc 41 * 2 ^ (t + 1) = 2 * (41 * 2 ^ t) := by ring
          _ < 2 * (2 * 3 ^ t) := by omega
          _ ≤ 3 * (2 * 3 ^ t) := by omega
          _ = 2 * 3 ^ (t + 1) := by ring

private lemma a058933_val : a058933 (41 * 2 ^ 24) = 49 := by
  unfold a058933
  have hlen_k : (Nat.primeFactorsList (41 * 2 ^ 24)).length = 25 := by
    rw [bigomega_mul_pow2 41 24 (by decide)]
    have h41 : (Nat.primeFactorsList 41).length = 1 := by
      rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 41), List.length_singleton]
    rw [h41]
  rw [hlen_k]
  let S := (Finset.Icc 1 (41 * 2 ^ 24)).filter (fun j => (Nat.primeFactorsList j).length = 25)
  let R_comp := (Finset.range 2625).filter (fun r =>
    r % 2 = 1 ∧ omegaAux (2 * r) r 2 ≤ 7 ∧ 2 * r ≤ 41 * 2 ^ omegaAux (2 * r) r 2)
  let R := (Finset.range 2625).filter (fun r =>
    r % 2 = 1 ∧ (Nat.primeFactorsList r).length ≤ 7 ∧
      2 * r ≤ 41 * 2 ^ (Nat.primeFactorsList r).length)
  have hR_eq : R = R_comp := by
    ext r
    simp only [R, R_comp, Finset.mem_filter, omegaAux_spec]
  have hR_comp_card : R_comp.card = 49 := by decide +kernel
  have hR_card : R.card = 49 := by rw [hR_eq, hR_comp_card]
  change S.card = 49
  rw [← hR_card]
  symm
  refine Finset.card_nbij (fun r => r * 2 ^ (25 - (Nat.primeFactorsList r).length)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨_, hodd, ht7, hle⟩ := hr
    have hr1 : 1 ≤ r := by omega
    set t := (Nat.primeFactorsList r).length
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Nat.mul_pos hr1 (by positivity)
    · have h25 : 25 - t = 1 + (24 - t) := by omega
      calc r * 2 ^ (25 - t) = (2 * r) * 2 ^ (24 - t) := by rw [h25]; ring
        _ ≤ (41 * 2 ^ t) * 2 ^ (24 - t) := Nat.mul_le_mul_right _ hle
        _ = 41 * (2 ^ t * 2 ^ (24 - t)) := by ring
        _ = 41 * 2 ^ 24 := by rw [← pow_add, show t + (24 - t) = 24 by omega]
    · rw [bigomega_mul_pow2 r (25 - t) hr1]
      omega
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hr1 hr2
    have hodd1 := hr1.2.1
    have hodd2 := hr2.2.1
    set a1 := 25 - (Nat.primeFactorsList r1).length
    set a2 := 25 - (Nat.primeFactorsList r2).length
    have ha_eq : a1 = a2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have heq' : r1 = r2 * 2 ^ (a2 - a1) := by
          have hpow : 2 ^ a2 = 2 ^ a1 * 2 ^ (a2 - a1) := by
            rw [← pow_add, show a1 + (a2 - a1) = a2 by omega]
          have hmul : r1 * 2 ^ a1 = (r2 * 2 ^ (a2 - a1)) * 2 ^ a1 := by
            calc r1 * 2 ^ a1 = r2 * 2 ^ a2 := heq
              _ = (r2 * 2 ^ (a2 - a1)) * 2 ^ a1 := by rw [hpow]; ring
          exact Nat.mul_right_cancel (by positivity) hmul
        have hpos : 1 ≤ a2 - a1 := by omega
        have heven : (r2 * 2 ^ (a2 - a1)) % 2 = 0 := by
          have hpow : 2 ^ (a2 - a1) = 2 * 2 ^ (a2 - a1 - 1) := by
            rw [← pow_succ', show (a2 - a1 - 1) + 1 = a2 - a1 by omega]
          rw [hpow, mul_left_comm]
          exact Nat.mul_mod_right 2 _
        omega
      · have heq' : r2 = r1 * 2 ^ (a1 - a2) := by
          have hpow : 2 ^ a1 = 2 ^ a2 * 2 ^ (a1 - a2) := by
            rw [← pow_add, show a2 + (a1 - a2) = a1 by omega]
          have hmul : r2 * 2 ^ a2 = (r1 * 2 ^ (a1 - a2)) * 2 ^ a2 := by
            calc r2 * 2 ^ a2 = r1 * 2 ^ a1 := heq.symm
              _ = (r1 * 2 ^ (a1 - a2)) * 2 ^ a2 := by rw [hpow]; ring
          exact Nat.mul_right_cancel (by positivity) hmul
        have hpos : 1 ≤ a1 - a2 := by omega
        have heven : (r1 * 2 ^ (a1 - a2)) % 2 = 0 := by
          have hpow : 2 ^ (a1 - a2) = 2 * 2 ^ (a1 - a2 - 1) := by
            rw [← pow_succ', show (a1 - a2 - 1) + 1 = a1 - a2 by omega]
          rw [hpow, mul_left_comm]
          exact Nat.mul_mod_right 2 _
        omega
    change r1 * 2 ^ a1 = r2 * 2 ^ a2 at heq
    rw [ha_eq] at heq
    exact Nat.mul_right_cancel (by positivity) heq
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hj_ub⟩, hj_len⟩ := hj
    obtain ⟨hodd, hj_eq, hlen⟩ := split2_spec j hj1
    set r := (split2 j).2
    set a := (split2 j).1
    set t := (Nat.primeFactorsList r).length
    have hta : t + a = 25 := by omega
    have ha_eq : a = 25 - t := by omega
    have h3t : 3 ^ t ≤ r := odd_pow3_le r hodd
    have ht_not25 : t ≠ 25 := by
      intro ht25
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, mul_one] at hj_eq
      have : r ≤ 41 * 2 ^ 24 := by omega
      rw [ht25] at h3t
      have hbad : 41 * 2 ^ 24 < 3 ^ 25 := by decide
      omega
    have ht24 : t ≤ 24 := by omega
    have h2r : 2 * r ≤ 41 * 2 ^ t := by
      have h25 : a = 1 + (24 - t) := by omega
      have hpow : 2 ^ 24 = 2 ^ t * 2 ^ (24 - t) := by
        rw [← pow_add, show t + (24 - t) = 24 by omega]
      have hmul : (2 * r) * 2 ^ (24 - t) ≤ (41 * 2 ^ t) * 2 ^ (24 - t) := by
        calc (2 * r) * 2 ^ (24 - t) = r * 2 ^ (1 + (24 - t)) := by ring
          _ = r * 2 ^ a := by rw [← h25]
          _ = j := hj_eq.symm
          _ ≤ 41 * 2 ^ 24 := hj_ub
          _ = (41 * 2 ^ t) * 2 ^ (24 - t) := by rw [hpow]; ring
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have ht7 : t ≤ 7 := by
      by_contra h8
      have hbad := pow3_gt_41_pow2 t (by omega)
      omega
    have hr_ub : r < 2625 := by
      have h2t : 2 ^ t ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) ht7
      have : 2 * r ≤ 41 * 2 ^ 7 := le_trans h2r (Nat.mul_le_mul_left _ h2t)
      omega
    refine ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_ub, hodd, ht7, h2r⟩), ?_⟩
    change r * 2 ^ (25 - t) = j
    rw [← ha_eq, ← hj_eq]

private lemma divisors_val : (41 * 2 ^ 24).divisors.card = 50 := by
  have hcop : Nat.Coprime 41 (2 ^ 24) := by decide
  rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]
  have h41 : (41 : ℕ).divisors.card = 2 := by
    rw [Nat.Prime.divisors (by decide : Nat.Prime 41), Finset.card_pair (by decide)]
  have h2 : (2 ^ 24).divisors.card = 25 := by
    rw [Nat.divisors_prime_pow (by decide : Nat.Prime 2), Finset.card_map, Finset.card_range]
  rw [h41, h2]

end OMA_oeis_a058953_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a058953.main) := by
  intro hmain
  have hcard : (41 * 2 ^ 24).divisors.card = OMA.S_oeis_a058953.a058933 (41 * 2 ^ 24) + 1 := by
    rw [OMA_oeis_a058953_Proof.divisors_val, OMA_oeis_a058953_Proof.a058933_val]
  have hres := (hmain 41 24 1 (by decide) le_rfl hcard).2 (by decide)
  have hm0 : (1 : ℕ) = 0 := hres.mpr ⟨(7 : ZMod 41), by decide⟩
  omega
