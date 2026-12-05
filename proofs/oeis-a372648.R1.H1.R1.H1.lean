-- Credit: @Qwer2077
import OMAReductions.R_oeis_a372648_R1_H1_R1

open OMA.S_oeis_a372648

private def trialDiv : ℕ → ℕ → ℕ → Bool
  | 0, m, d => decide (m < d * d)
  | fuel + 1, m, d =>
    if m < d * d then true
    else if m % d = 0 then false
    else trialDiv fuel m (d + 1)

private lemma trialDiv_sound : ∀ (fuel m d : ℕ), trialDiv fuel m d = true →
    ∀ k, d ≤ k → k * k ≤ m → m % k ≠ 0
  | 0, m, d, h, k, hdk, hk2 => by
    simp only [trialDiv, decide_eq_true_eq] at h
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, m, d, h, k, hdk, hk2 => by
    unfold trialDiv at h
    split_ifs at h with hlt hmod
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · by_cases hkd : k = d
      · subst hkd; exact hmod
      · exact trialDiv_sound fuel m (d + 1) h k (by omega) hk2

private lemma trialDiv_of_prime : ∀ (fuel m d : ℕ), m.Prime → 2 ≤ d →
    m < (d + fuel) * (d + fuel) → trialDiv fuel m d = true
  | 0, m, d, _, _, hlt => by simpa [trialDiv] using hlt
  | fuel + 1, m, d, hm, hd2, hlt => by
    unfold trialDiv
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with rfl | rfl
      · omega
      · nlinarith
    · exact trialDiv_of_prime fuel m (d + 1) hm (by omega) (by
        rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hlt)

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && trialDiv 500 m 2

private lemma isPrimeB_sound {m : ℕ} (h : isPrimeB m = true) : m.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hm2, htd⟩
  refine ⟨by rw [Nat.isUnit_iff]; omega, fun a b hab => ?_⟩
  by_cases ha : a ≤ 1
  · left; rw [Nat.isUnit_iff]
    have : a ≠ 0 := fun h0 => by subst h0; simp at hab; omega
    omega
  · by_cases hb : b ≤ 1
    · right; rw [Nat.isUnit_iff]
      have : b ≠ 0 := fun h0 => by subst h0; simp at hab; omega
      omega
    · exfalso
      have hmin_sq : min a b * min a b ≤ m := by
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]; calc a * a ≤ a * b := Nat.mul_le_mul_left a hle
            _ = m := hab.symm
        · rw [min_eq_right (Nat.le_of_not_le hle)]
          calc b * b ≤ a * b := Nat.mul_le_mul_right b (Nat.le_of_not_le hle)
            _ = m := hab.symm
      have hdiv : min a b ∣ m := by
        rw [hab]
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]; exact dvd_mul_right a b
        · rw [min_eq_right (Nat.le_of_not_le hle)]; exact dvd_mul_left b a
      exact trialDiv_sound 500 m 2 htd (min a b) (by omega) hmin_sq (Nat.mod_eq_zero_of_dvd hdiv)

private lemma isPrimeB_of_prime {m : ℕ} (hm : m.Prime) (hmlt : m < 250000) : isPrimeB m = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hm.two_le, trialDiv_of_prime 500 m 2 hm (by omega) (by omega)⟩

private lemma isPrimeB_iff {m : ℕ} (hm : m < 250000) : isPrimeB m = true ↔ m.Prime :=
  ⟨isPrimeB_sound, fun h => isPrimeB_of_prime h hm⟩

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModAux_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel →
    powModAux fuel a e m = (a ^ e) % m
  | 0, a, e, m, hlt => by
    have he : e = 0 := by simp at hlt; omega
    subst he; simp [powModAux]
  | fuel + 1, a, e, m, hlt => by
    unfold powModAux
    split_ifs with h0 hev
    · subst h0; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [Nat.mul_mod, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m, Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m, Nat.mod_mod]

private def powMod (a e m : ℕ) : ℕ := powModAux 32 a e m

private lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 32) : powMod a e m = (a ^ e) % m :=
  powModAux_eq 32 a e m he

private def facProd (fs : List (ℕ × ℕ)) : ℕ :=
  fs.foldl (fun acc x => acc * x.1 ^ x.2) 1

private lemma facProd_eq (fs : List (ℕ × ℕ)) :
    facProd fs = (fs.map (fun x => x.1 ^ x.2)).prod := by
  have aux : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc x => acc * x.1 ^ x.2) init = init * (l.map (fun x => x.1 ^ x.2)).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
  simpa [facProd] using aux fs 1

private lemma prime_dvd_facProd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hall : ∀ x ∈ fs, x.1.Prime) (hdvd : q ∣ (fs.map (fun x => x.1 ^ x.2)).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil =>
    simp at hdvd
    exact absurd hdvd hq.ne_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h1
      have hxp : x.1.Prime := hall x (List.mem_cons_self)
      rcases hxp.eq_one_or_self_of_dvd q hqx with hq1 | heq
      · exact absurd hq1 hq.ne_one
      · exact ⟨x, List.mem_cons_self, heq⟩
    · obtain ⟨y, hy, heq⟩ := ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) h2
      exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩

private def checkLucas (N a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (3 ≤ N) && decide (N < 2 ^ 32) &&
  decide (facProd fs = N - 1) &&
  decide (powMod a (N - 1) N = 1) &&
  fs.all (fun x => isPrimeB x.1 && decide (powMod a ((N - 1) / x.1) N ≠ 1))

private lemma checkLucas_sound {N a : ℕ} {fs : List (ℕ × ℕ)}
    (hc : checkLucas N a fs = true) : N.Prime := by
  unfold checkLucas at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨hN3, hNlt⟩, hfac⟩, hpow1⟩, hall⟩
  rw [facProd_eq] at hfac
  have : NeZero N := ⟨by omega⟩
  have ha_pow : (a : ZMod N) ^ (N - 1) = 1 := by
    have hm : a ^ (N - 1) % N = 1 := by rw [← powMod_eq (by omega)]; exact hpow1
    have hpos : 1 ≤ a ^ (N - 1) := by
      by_contra h0; push Not at h0
      have : a ^ (N - 1) = 0 := by omega
      rw [this] at hm; simp at hm
    have hdvd : N ∣ a ^ (N - 1) - 1 := by
      have hdm : N * (a ^ (N - 1) / N) + a ^ (N - 1) % N = a ^ (N - 1) := Nat.div_add_mod _ _
      rw [hm] at hdm
      exact ⟨a ^ (N - 1) / N, by omega⟩
    have hcast : ((a ^ (N - 1) - 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hisu : IsUnit (a : ZMod N) := by
    refine ⟨⟨(a : ZMod N), (a : ZMod N) ^ (N - 2), ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', show N - 2 + 1 = N - 1 by omega, ha_pow]
    · rw [← pow_succ, show N - 2 + 1 = N - 1 by omega, ha_pow]
  obtain ⟨u, hu⟩ := hisu
  have hu_pow : u ^ (N - 1) = 1 := by
    apply Units.ext
    simpa [hu] using ha_pow
  have hord_dvd : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = N - 1 := by
    by_contra hne
    have hlt : orderOf u < N - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    have hord_pos : 0 < orderOf u := orderOf_pos u
    set m := (N - 1) / orderOf u
    have hm_mul : orderOf u * m = N - 1 := Nat.mul_div_cancel' hord_dvd
    have hm_gt1 : 1 < m := by
      by_contra hle; push Not at hle
      have : orderOf u * m ≤ orderOf u * 1 := Nat.mul_le_mul_left _ hle
      omega
    set q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hqN : q ∣ N - 1 := hqm.trans ⟨orderOf u, by rw [← hm_mul, mul_comm]⟩
    have hfs_p : ∀ x ∈ fs, x.1.Prime := fun x hx => isPrimeB_sound (hall x hx).1
    obtain ⟨x, hx, hqx⟩ := prime_dvd_facProd hq hfs_p (by rwa [hfac])
    have hq_ne : powMod a ((N - 1) / x.1) N ≠ 1 := (hall x hx).2
    rw [← hqx] at hq_ne
    have hord_div : orderOf u ∣ (N - 1) / q := by
      rcases hqm with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have : orderOf u * t * q = N - 1 := by rw [← hm_mul, ht]; ring
      exact (Nat.div_eq_of_eq_mul_left hq.pos this.symm)
    have huq : u ^ ((N - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_div
    have haq : (a : ZMod N) ^ ((N - 1) / q) = 1 := by
      have := congrArg Units.val huq
      simpa [hu] using this
    have hmod_eq : a ^ ((N - 1) / q) % N = 1 % N := by
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      exact haq
    rw [Nat.mod_eq_of_lt (by omega : 1 < N), ← powMod_eq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hmod_eq
    exact hq_ne hmod_eq
  have hdvd_tot : N - 1 ∣ N.totient := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have htot_ge : N - 1 ≤ N.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  by_contra hnp
  set d := N.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ N := Nat.minFac_dvd N
  have hd_lt : d < N := by
    have hsq : d ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
    have hd2 := hd_prime.two_le
    nlinarith
  have hsub : (Finset.range N).filter N.Coprime ⊆ ((Finset.range N).erase 0).erase d := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hy.1⟩
    · intro hyd; subst hyd
      have : d ∣ Nat.gcd N d := Nat.dvd_gcd hd_dvd (dvd_refl d)
      rw [hy.2.gcd_eq_one] at this
      exact hd_prime.ne_one (Nat.dvd_one.mp this)
    · intro hy0; subst hy0
      have : N = 1 := by simpa using hy.2
      omega
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hd_mem : d ∈ (Finset.range N).erase 0 :=
    Finset.mem_erase.mpr ⟨hd_prime.ne_zero, Finset.mem_range.mpr hd_lt⟩
  have hcard : ((Finset.range N).filter N.Coprime).card ≤ N - 2 := by
    calc ((Finset.range N).filter N.Coprime).card
        ≤ (((Finset.range N).erase 0).erase d).card := Finset.card_le_card hsub
      _ = ((Finset.range N).erase 0).card - 1 := Finset.card_erase_of_mem hd_mem
      _ = (Finset.range N).card - 1 - 1 := by rw [Finset.card_erase_of_mem h0_mem]
      _ = N - 2 := by rw [Finset.card_range]; omega
  rw [← Nat.totient_eq_card_coprime] at hcard
  omega

private def isPB (p q : ℕ) : Bool := isPrimeB q && decide (q ≠ p)

private lemma isPB_iff {p q : ℕ} (hq : q < 250000) : isPB p q = true ↔ q.Prime ∧ q ≠ p := by
  simp [isPB, isPrimeB_iff hq]

private lemma nth_skip_eq {p i x : ℕ} (hxlt : x < 250000) (hx : isPB p x = true)
    (hc : ((List.range x).filter (isPB p)).length = i) :
    Nat.nth (fun q => q.Prime ∧ q ≠ p) i = x := by
  have hPx : x.Prime ∧ x ≠ p := (isPB_iff hxlt).mp hx
  have hcnt : Nat.count (fun q => q.Prime ∧ q ≠ p) x = i := by
    rw [Nat.count_eq_card_filter_range, ← hc]
    have hnd : ((List.range x).filter (isPB p)).Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext y
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hy, hP⟩ => ⟨hy, (isPB_iff (by omega)).mpr hP⟩, fun ⟨hy, hpb⟩ => ⟨hy, (isPB_iff (by omega)).mp hpb⟩⟩
  rw [← hcnt]
  exact Nat.nth_count hPx

private lemma prod_range_eq_list_prod (f : ℕ → ℕ) :
    ∀ (qs : List ℕ), (∀ i (hi : i < qs.length), f i = qs[i]) →
      ∏ i ∈ Finset.range qs.length, f i = qs.prod := by
  intro qs
  induction qs using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l a ih =>
    intro h
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ, List.prod_append,
      List.prod_singleton]
    congr 1
    · apply ih
      intro i hi
      have := h i (by simp; omega)
      simpa [List.getElem_append_left hi] using this
    · have := h l.length (by simp)
      simpa using this

private lemma Q_eq_of_list {k p j : ℕ} (hpk : prime k = p) {qs : List ℕ}
    (hlen : qs.length = j)
    (hqs : ∀ i (hi : i < j), qs.get ⟨i, by omega⟩ < 250000 ∧ isPB p (qs.get ⟨i, by omega⟩) = true ∧
      ((List.range (qs.get ⟨i, by omega⟩)).filter (isPB p)).length = i) :
    Q k j = qs.prod := by
  unfold Q
  rw [hpk, ← hlen]
  apply prod_range_eq_list_prod
  intro i hi
  have := hqs i (by omega)
  exact nth_skip_eq this.1 this.2.1 this.2.2

private lemma exists_k_of_prime {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {qs : List ℕ} (hlen : qs.length = n)
    (hqs : (List.range n).all (fun i =>
      let x := qs.getD i 0
      decide (x < 250000) && isPB p x && decide (((List.range x).filter (isPB p)).length = i)) = true)
    (hprimes : ∀ j, 1 ≤ j → j < n → ((qs.take j).prod + p).Prime)
    (hcomp : ¬ (qs.prod + p).Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ A237196 k = n := by
  let k := Nat.count Nat.Prime p + 1
  have hpk : prime k = p := by
    unfold prime
    show Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p
    exact Nat.nth_count hp
  have hqs' : ∀ i (hi : i < n), qs.get ⟨i, by omega⟩ < 250000 ∧ isPB p (qs.get ⟨i, by omega⟩) = true ∧
      ((List.range (qs.get ⟨i, by omega⟩)).filter (isPB p)).length = i := by
    intro i hi
    rw [List.all_eq_true] at hqs
    have hmem := hqs i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    have hget : qs.getD i 0 = qs.get ⟨i, by omega⟩ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < qs.length by omega)]
    rw [hget] at hmem; exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
  have hQ_take : ∀ j, j ≤ n → Q k j = (qs.take j).prod := by
    intro j hj
    apply Q_eq_of_list hpk (by simp [hlen, hj])
    intro i hi
    have hget : (qs.take j).get ⟨i, by simp [hlen, hj]; omega⟩ = qs.get ⟨i, by omega⟩ := by simp
    simpa [hget] using hqs' i (by omega)
  refine ⟨k, by omega, ?_⟩
  unfold A237196
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨hn, ?_⟩
    rw [hQ_take n (le_refl n), List.take_of_length_le (by omega), hpk]
    exact hcomp
  · apply le_csInf
    · refine ⟨n, hn, ?_⟩
      rw [hQ_take n (le_refl n), List.take_of_length_le (by omega), hpk]
      exact hcomp
    · rintro j ⟨hj1, hjc⟩
      by_contra hlt
      push Not at hlt
      rw [hQ_take j (by omega), hpk] at hjc
      exact hjc (hprimes j hj1 hlt)

private lemma not_prime_of_mul {m d q : ℕ} (hd : 1 < d) (hq : 1 < q) (h : d * q = m) :
    ¬ m.Prime := by
  intro hm
  have hdvd : d ∣ m := ⟨q, h.symm⟩
  rcases hm.eq_one_or_self_of_dvd d hdvd with h1 | h2
  · omega
  · subst h2
    have : d * 1 < d * q := Nat.mul_lt_mul_of_pos_left hq (by omega)
    omega

theorem OMA.solution : OMA.R_oeis_a372648_R1_H1_R1.H1 := by
  intro n hn1 hn10
  interval_cases n
  · -- n = 1, p = 7
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 7 = true)) (by omega) (qs := [2]) (by decide)
    · decide +kernel
    · intro j hj1 hjl; omega
    · change ¬ Nat.Prime 9; exact not_prime_of_mul (d := 3) (q := 3) (by omega) (by omega) (by decide)
  · -- n = 2, p = 29
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 29 = true)) (by omega) (qs := [2, 3]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 31; exact isPrimeB_sound (by decide +kernel : isPrimeB 31 = true)
    · change ¬ Nat.Prime 35; exact not_prime_of_mul (d := 5) (q := 7) (by omega) (by omega) (by decide)
  · -- n = 3, p = 191
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 191 = true)) (by omega) (qs := [2, 3, 5]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 193; exact isPrimeB_sound (by decide +kernel : isPrimeB 193 = true)
      · change Nat.Prime 197; exact isPrimeB_sound (by decide +kernel : isPrimeB 197 = true)
    · change ¬ Nat.Prime 221; exact not_prime_of_mul (d := 13) (q := 17) (by omega) (by omega) (by decide)
  · -- n = 4, p = 2
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 2 = true)) (by omega) (qs := [3, 5, 7, 11]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 5; exact isPrimeB_sound (by decide +kernel : isPrimeB 5 = true)
      · change Nat.Prime 17; exact isPrimeB_sound (by decide +kernel : isPrimeB 17 = true)
      · change Nat.Prime 107; exact isPrimeB_sound (by decide +kernel : isPrimeB 107 = true)
    · change ¬ Nat.Prime 1157; exact not_prime_of_mul (d := 13) (q := 89) (by omega) (by omega) (by decide)
  · -- n = 5, p = 3
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 3 = true)) (by omega) (qs := [2, 5, 7, 11, 13]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 5; exact isPrimeB_sound (by decide +kernel : isPrimeB 5 = true)
      · change Nat.Prime 13; exact isPrimeB_sound (by decide +kernel : isPrimeB 13 = true)
      · change Nat.Prime 73; exact isPrimeB_sound (by decide +kernel : isPrimeB 73 = true)
      · change Nat.Prime 773; exact isPrimeB_sound (by decide +kernel : isPrimeB 773 = true)
    · change ¬ Nat.Prime 10013; exact not_prime_of_mul (d := 17) (q := 589) (by omega) (by omega) (by decide)
  · -- n = 6, p = 101
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 101 = true)) (by omega) (qs := [2, 3, 5, 7, 11, 13]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 103; exact isPrimeB_sound (by decide +kernel : isPrimeB 103 = true)
      · change Nat.Prime 107; exact isPrimeB_sound (by decide +kernel : isPrimeB 107 = true)
      · change Nat.Prime 131; exact isPrimeB_sound (by decide +kernel : isPrimeB 131 = true)
      · change Nat.Prime 311; exact isPrimeB_sound (by decide +kernel : isPrimeB 311 = true)
      · change Nat.Prime 2411; exact isPrimeB_sound (by decide +kernel : isPrimeB 2411 = true)
    · change ¬ Nat.Prime 30131; exact not_prime_of_mul (d := 29) (q := 1039) (by omega) (by omega) (by decide)
  · -- n = 7, p = 5
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 5 = true)) (by omega) (qs := [2, 3, 7, 11, 13, 17, 19]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 7; exact isPrimeB_sound (by decide +kernel : isPrimeB 7 = true)
      · change Nat.Prime 11; exact isPrimeB_sound (by decide +kernel : isPrimeB 11 = true)
      · change Nat.Prime 47; exact isPrimeB_sound (by decide +kernel : isPrimeB 47 = true)
      · change Nat.Prime 467; exact isPrimeB_sound (by decide +kernel : isPrimeB 467 = true)
      · change Nat.Prime 6011; exact isPrimeB_sound (by decide +kernel : isPrimeB 6011 = true)
      · change Nat.Prime 102107; exact checkLucas_sound (by decide +kernel : checkLucas 102107 2 [(2, 1), (19, 1), (2687, 1)] = true)
    · change ¬ Nat.Prime 1939943; exact not_prime_of_mul (d := 389) (q := 4987) (by omega) (by omega) (by decide)
  · -- n = 8, p = 107
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 107 = true)) (by omega) (qs := [2, 3, 5, 7, 11, 13, 17, 19]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 109; exact isPrimeB_sound (by decide +kernel : isPrimeB 109 = true)
      · change Nat.Prime 113; exact isPrimeB_sound (by decide +kernel : isPrimeB 113 = true)
      · change Nat.Prime 137; exact isPrimeB_sound (by decide +kernel : isPrimeB 137 = true)
      · change Nat.Prime 317; exact isPrimeB_sound (by decide +kernel : isPrimeB 317 = true)
      · change Nat.Prime 2417; exact isPrimeB_sound (by decide +kernel : isPrimeB 2417 = true)
      · change Nat.Prime 30137; exact isPrimeB_sound (by decide +kernel : isPrimeB 30137 = true)
      · change Nat.Prime 510617; exact checkLucas_sound (by decide +kernel : checkLucas 510617 3 [(2, 3), (83, 1), (769, 1)] = true)
    · change ¬ Nat.Prime 9699797; exact not_prime_of_mul (d := 1579) (q := 6143) (by omega) (by omega) (by decide)
  · -- n = 9, p = 41
    apply exists_k_of_prime (isPrimeB_sound (by decide +kernel : isPrimeB 41 = true)) (by omega) (qs := [2, 3, 5, 7, 11, 13, 17, 19, 23]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 43; exact isPrimeB_sound (by decide +kernel : isPrimeB 43 = true)
      · change Nat.Prime 47; exact isPrimeB_sound (by decide +kernel : isPrimeB 47 = true)
      · change Nat.Prime 71; exact isPrimeB_sound (by decide +kernel : isPrimeB 71 = true)
      · change Nat.Prime 251; exact isPrimeB_sound (by decide +kernel : isPrimeB 251 = true)
      · change Nat.Prime 2351; exact isPrimeB_sound (by decide +kernel : isPrimeB 2351 = true)
      · change Nat.Prime 30071; exact isPrimeB_sound (by decide +kernel : isPrimeB 30071 = true)
      · change Nat.Prime 510551; exact checkLucas_sound (by decide +kernel : checkLucas 510551 41 [(2, 1), (5, 2), (10211, 1)] = true)
      · change Nat.Prime 9699731; exact checkLucas_sound (by decide +kernel : checkLucas 9699731 2 [(2, 1), (5, 1), (619, 1), (1567, 1)] = true)
    · change ¬ Nat.Prime 223092911; exact not_prime_of_mul (d := 29) (q := 7692859) (by omega) (by omega) (by decide)
  · -- n = 10, p = 37872221
    apply exists_k_of_prime (checkLucas_sound (by decide +kernel : checkLucas 37872221 3 [(2, 2), (5, 1), (953, 1), (1987, 1)] = true)) (by omega) (qs := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]) (by decide)
    · decide +kernel
    · intro j hj1 hjl
      interval_cases j
      · change Nat.Prime 37872223; exact checkLucas_sound (by decide +kernel : checkLucas 37872223 3 [(2, 1), (3, 1), (107, 1), (58991, 1)] = true)
      · change Nat.Prime 37872227; exact checkLucas_sound (by decide +kernel : checkLucas 37872227 2 [(2, 1), (7, 1), (17, 1), (227, 1), (701, 1)] = true)
      · change Nat.Prime 37872251; exact checkLucas_sound (by decide +kernel : checkLucas 37872251 2 [(2, 1), (5, 3), (13, 1), (43, 1), (271, 1)] = true)
      · change Nat.Prime 37872431; exact checkLucas_sound (by decide +kernel : checkLucas 37872431 14 [(2, 1), (5, 1), (17, 1), (222779, 1)] = true)
      · change Nat.Prime 37874531; exact checkLucas_sound (by decide +kernel : checkLucas 37874531 6 [(2, 1), (5, 1), (479, 1), (7907, 1)] = true)
      · change Nat.Prime 37902251; exact checkLucas_sound (by decide +kernel : checkLucas 37902251 2 [(2, 1), (5, 3), (151609, 1)] = true)
      · change Nat.Prime 38382731; exact checkLucas_sound (by decide +kernel : checkLucas 38382731 2 [(2, 1), (5, 1), (467, 1), (8219, 1)] = true)
      · change Nat.Prime 47571911; exact checkLucas_sound (by decide +kernel : checkLucas 47571911 7 [(2, 1), (5, 1), (73, 1), (65167, 1)] = true)
      · change Nat.Prime 260965091; exact checkLucas_sound (by decide +kernel : checkLucas 260965091 2 [(2, 1), (5, 1), (1873, 1), (13933, 1)] = true)
    · change ¬ Nat.Prime 6507565451; exact not_prime_of_mul (d := 977) (q := 6660763) (by omega) (by omega) (by decide)
