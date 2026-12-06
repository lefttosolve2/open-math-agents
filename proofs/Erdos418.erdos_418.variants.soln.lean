import FormalConjectures.ErdosProblems.«418»

private def T : ℕ := 1018406
private def oddP : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009]
private def pB (k n : ℕ) : Bool := 2 ≤ n && (List.range k).all fun d => d < 2 || n < d * d || n % d != 0
private def nOK (r ph P : ℕ) : Bool := T < ph || (T - ph) % (2 * r - ph) != 0 || (T - ph) / (2 * r - ph) ≤ P || !pB 1010 ((T - ph) / (2 * r - ph))
private def sub : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: L, r, ph => if T ≤ r * p * p then true else nOK (r * p) (ph * (p - 1)) p && sub L (r * p) (ph * (p - 1)) && sub L r ph

private lemma pB_of_p (k n : ℕ) (hn : n.Prime) : pB k n = true := by
  unfold pB; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hn.two_le, fun d _ => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl (Or.inl h2)
  by_cases h3 : n < d * d
  · exact Or.inl (Or.inr h3)
  refine Or.inr fun hm => ?_
  rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with h | rfl
  · omega
  · push Not at h3; nlinarith

private lemma sub_snd : ∀ (L : List ℕ) (r ph : ℕ), sub L r ph = true → L.Pairwise (· < ·) →
    (∀ s ∈ L, 1 ≤ s) → 0 < r → ph ≤ r → ∀ S : List ℕ, S.Sublist L → S ≠ [] → ∀ q : ℕ, q.Prime →
    (∀ s ∈ S, s < q) → r * S.prod * q < T →
    q * (2 * (r * S.prod) - ph * (S.map (· - 1)).prod) + ph * (S.map (· - 1)).prod = T → False := fun L => by
  induction L with
  | nil => intro _ _ _ _ _ _ _ S hS hne; exact absurd (List.sublist_nil.1 hS) hne
  | cons p L ih =>
    intro r ph h hsrt hpos hr hph S hS hne q hq hSq hsz heq
    have hpL := (List.pairwise_cons.1 hsrt).1; have hsrtL := (List.pairwise_cons.1 hsrt).2
    have hp1 : 1 ≤ p := hpos p (by simp); have hposL : ∀ s ∈ L, 1 ≤ s := fun s hs => hpos s (by simp [hs])
    unfold sub at h; split_ifs at h with hT
    · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hne
      have hps : p ≤ s := (List.mem_cons.1 (hS.subset hs)).elim (by omega) fun h' => (hpL s h').le
      have hsq : s < q := hSq s hs
      have hpp : 0 < S.prod := by
        have hSp : ∀ x ∈ S, 1 ≤ x := fun x hx => hpos x (hS.subset hx)
        clear hS hne hSq hsz heq hs
        induction S with | nil => simp | cons a l ih' => rw [List.prod_cons]; exact Nat.mul_pos (hSp a (by simp)) (ih' fun x hx => hSp x (by simp [hx]))
      have e1 : r * p * p ≤ r * s * q := Nat.mul_le_mul (Nat.mul_le_mul_left r hps) (by omega)
      have e2 : r * s * q ≤ r * S.prod * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left r (Nat.le_of_dvd hpp (List.dvd_prod hs)))
      omega
    · simp only [Bool.and_eq_true] at h; obtain ⟨⟨hnd, hs1⟩, hs2⟩ := h
      cases hS with
      | cons _ hS' => exact ih r ph hs2 hsrtL hposL hr hph S hS' hne q hq hSq hsz heq
      | cons_cons _ hS' =>
        rename_i S'; have hpq : p < q := hSq p (by simp)
        by_cases hS'0 : S' = []
        · subst hS'0; simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at heq
          have h1 : T - ph * (p - 1) = q * (2 * (r * p) - ph * (p - 1)) := by omega
          have hfr : 0 < 2 * (r * p) - ph * (p - 1) := by have := Nat.mul_le_mul hph (Nat.sub_le p 1); have := Nat.mul_pos hr hp1; omega
          unfold nOK at hnd
          rw [show (T - ph * (p - 1)) % (2 * (r * p) - ph * (p - 1)) = 0 by rw [h1]; exact Nat.mul_mod_left _ _,
            show (T - ph * (p - 1)) / (2 * (r * p) - ph * (p - 1)) = q by rw [h1]; exact Nat.mul_div_cancel _ hfr, pB_of_p 1010 q hq] at hnd
          simp at hnd; omega
        · refine ih (r * p) (ph * (p - 1)) hs1 hsrtL hposL (Nat.mul_pos hr hp1) (Nat.mul_le_mul hph (Nat.sub_le p 1)) S' hS' hS'0 q hq (fun s hs => hSq s (by simp [hs])) ?_ ?_
          · simp only [List.prod_cons] at hsz; calc r * p * S'.prod * q = r * (p * S'.prod) * q := by ring
              _ < T := hsz
          · simp only [List.prod_cons, List.map_cons] at heq
            rw [show r * (p * S'.prod) = r * p * S'.prod by ring, show ph * ((p - 1) * (S'.map (· - 1)).prod) = ph * (p - 1) * (S'.map (· - 1)).prod by ring] at heq; exact heq

private lemma sub_ck : sub oddP 1 1 = true := by decide +kernel
private lemma oddP_srt : oddP.Pairwise (· < ·) := by decide +kernel
private lemma cmp_ck : (List.range 1010).all (fun n => n == 2 || !pB 32 n || oddP.contains n) = true := by decide +kernel
private lemma allP_ck : oddP.all (fun s => pB 32 s && decide (s < 1024)) = true := by decide +kernel
private def covL : List ℕ := [3, 5, 7, 13, 17, 241]
private lemma cov_ck : ((List.range 24).all (fun i => covL.any fun q => (2 ^ i * 509203) % q == 1) && covL.all fun q => 2 ^ 24 % q == 1) = true := by decide +kernel

private lemma oddP_p (s : ℕ) (hs : s ∈ oddP) : s.Prime := by
  have h := List.all_eq_true.1 allP_ck s hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1; unfold pB at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp; rw [pow_two] at hsq
  have hdk : s.minFac < 32 := by by_contra hc; push Not at hc; have := Nat.mul_le_mul hc hc; omega
  rcases h1.2 s.minFac hdk with (h' | h') | h'
  · have := (Nat.minFac_prime (by omega : s ≠ 1)).two_le; omega
  · omega
  · exact h' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd s))

private lemma base_odd (m : ℕ) (hodd : Odd m) (h : 2 * m - m.totient = T) : False := by
  have hT : T = 2 * 509203 := rfl
  have hm1 : 1 < m := by
    rcases m with _ | _ | m
    · simp at hodd
    · simp [hT] at h
    · omega
  have hlt : m.totient < m := Nat.totient_lt m hm1; have hmT : m < T := by omega
  have hsq : Squarefree m := Nat.squarefree_iff_prime_squarefree.2 fun p hp hpp => by
    have h1 : p ∣ m := dvd_trans ⟨p, rfl⟩ hpp
    have h2 : p ∣ m.totient := dvd_trans (by rw [← pow_two, Nat.totient_prime_pow hp (by norm_num)]; simp) (Nat.totient_dvd_of_dvd hpp)
    have h4 : p ∣ 2 * 509203 := by have := Nat.dvd_sub (dvd_mul_of_dvd_right h1 2) h2; rwa [h, hT] at this
    rcases (Nat.Prime.dvd_mul hp).1 h4 with h6 | h6
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h6; subst this
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h1)
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 509203)).1 h6; subst this
      have := Nat.le_of_dvd (by omega) hpp; omega
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hm1
  set q := m.primeFactors.max' hne
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _)
  have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ _)
  set r := m / q; have hmr : m = q * r := (Nat.mul_div_cancel' hqm).symm
  have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmr; omega
  have hrsq : Squarefree r := hsq.squarefree_of_dvd ⟨q, by rw [hmr, mul_comm]⟩
  have hqr : ¬q ∣ r := fun ⟨c, hc⟩ => hq.one_lt.ne' (Nat.isUnit_iff.1 (hsq q ⟨c, by rw [hmr, hc]; ring⟩))
  have htot : m.totient = (q - 1) * r.totient := by rw [hmr, Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hq).2 hqr), Nat.totient_prime hq]
  have hrodd : Odd r := (Nat.odd_mul.1 (hmr ▸ hodd)).2
  have hlt_q (s : ℕ) (hs : s ∈ r.primeFactors) : s < q := by
    have hsm : s ∈ m.primeFactors := by rw [Nat.mem_primeFactors] at hs ⊢; exact ⟨hs.1, dvd_trans hs.2.1 ⟨q, by rw [hmr, mul_comm]⟩, by omega⟩
    have := Finset.le_max' _ _ hsm
    have : s ≠ q := fun e => hqr (e ▸ Nat.dvd_of_mem_primeFactors hs)
    omega
  have hphr : r.totient ≤ r := Nat.totient_le r
  have heq : q * (2 * r - r.totient) + r.totient = T := by
    rw [htot, hmr] at h
    obtain ⟨b, hb⟩ : ∃ b, r = r.totient + b := ⟨r - r.totient, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, q = c + 1 := ⟨q - 1, by have := hq.one_lt; omega⟩
    have e1 : 2 * r - r.totient = r.totient + 2 * b := by omega
    rw [e1]; generalize r.totient = a at h hb e1 ⊢; rw [hb, hc] at h; rw [hc]; simp only [Nat.add_sub_cancel] at h
    rw [show 2 * ((c + 1) * (a + b)) = c * a + ((c + 1) * (a + 2 * b) + a) by ring] at h; omega
  by_cases hr1 : r = 1
  · rw [hr1, Nat.totient_one, hT] at heq; rw [show q = 1018405 by omega] at hq; norm_num at hq
  set S := oddP.filter fun s => decide (s ∣ r)
  have hSnd : S.Nodup := (oddP_srt.imp ne_of_lt).filter _
  have hSfin : S.toFinset = r.primeFactors := by
    ext s; simp only [List.mem_toFinset, S, List.mem_filter, decide_eq_true_eq, Nat.mem_primeFactors]
    refine ⟨fun ⟨h1, h2⟩ => ⟨oddP_p s h1, h2, hr0⟩, fun ⟨h1, h2, _⟩ => ⟨?_, h2⟩⟩
    have hs2 : s ≠ 2 := fun e => (Nat.not_even_iff_odd.2 hrodd) (even_iff_two_dvd.2 (e ▸ h2))
    have hlt1 : s < 1010 := by
      have hs' := hlt_q s (Nat.mem_primeFactors.2 ⟨h1, h2, hr0⟩)
      have hsr : s ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) h2
      have : s * s < T := calc s * s ≤ r * s := Nat.mul_le_mul_right s hsr
        _ < r * q := Nat.mul_lt_mul_of_pos_left hs' (Nat.pos_of_ne_zero hr0)
        _ = m := by rw [hmr]; ring
        _ < T := hmT
      rw [hT] at this; nlinarith
    have h' := List.all_eq_true.1 cmp_ck s (List.mem_range.2 hlt1)
    rw [pB_of_p 32 s h1] at h'; simpa [hs2] using h'
  have hSprod : S.prod = r := by have := List.prod_toFinset (fun s => s) hSnd; rw [hSfin, Nat.prod_primeFactors_of_squarefree hrsq] at this; rw [this, List.map_id']
  have hSphi : (S.map (· - 1)).prod = r.totient := by
    rw [← List.prod_toFinset (· - 1) hSnd, hSfin]
    have h1 := Nat.totient_mul_prod_primeFactors r; rw [Nat.prod_primeFactors_of_squarefree hrsq] at h1
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hrsq.ne_zero) (by rw [h1, mul_comm])).symm
  have hSne : S ≠ [] := fun h0 => Finset.not_nonempty_empty (by rw [← show r.primeFactors = ∅ by rw [← hSfin, h0]; rfl]; exact Nat.nonempty_primeFactors.2 (by omega))
  refine sub_snd oddP 1 1 sub_ck oddP_srt (fun s hs => (oddP_p s hs).one_lt.le) (by norm_num) le_rfl S List.filter_sublist hSne q hq
    (fun s hs => hlt_q s (hSfin ▸ List.mem_toFinset.2 hs)) (by rw [hSprod, one_mul, mul_comm, ← hmr]; exact hmT) (by rw [hSprod, hSphi, one_mul, one_mul]; exact heq)

private lemma ev_of (n X : ℕ) (h : n - n.totient = 2 * X) (hX : 0 < X) : ∃ m, n = 2 * m ∧ 2 ≤ m := by
  have hn3 : 3 ≤ n := by by_contra hc; push Not at hc; interval_cases n <;> simp at h <;> omega
  obtain ⟨a, ha⟩ := Nat.totient_even (by omega : 2 < n); have := Nat.totient_le n
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨b, hb⟩ <;> [exact ⟨m, by omega, by omega⟩; omega]

theorem OMA.solution : type_of% @Erdos418.erdos_418.variants.soln := by
  rintro x ⟨k, rfl⟩ ⟨n, hn⟩
  induction k generalizing n with
  | zero =>
    have h' : n - n.totient = 2 * 509203 := by simpa using hn
    obtain ⟨m, rfl, hm2⟩ := ev_of n 509203 h' (by norm_num)
    rcases Nat.even_or_odd m with hme | hmo
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.1 hme)] at h'
      by_cases hm : m = 2
      · subst hm; norm_num at h'
      · obtain ⟨c, hc⟩ := hme; obtain ⟨a, ha⟩ := Nat.totient_even (by omega : 2 < m); have := Nat.totient_le m; omega
    · rw [Nat.totient_mul (Nat.coprime_two_left.2 hmo), Nat.totient_two, one_mul] at h'; exact base_odd m hmo h'
  | succ k ih =>
    set X := 2 ^ k * 509203 with hX
    have hX2 : 509203 ≤ X := by rw [hX]; nlinarith [Nat.one_le_two_pow (n := k)]
    have e2 : 2 ^ (k + 1 + 1) * 509203 = 2 * (2 * X) := by rw [hX]; ring
    have e1 : 2 ^ (k + 1) * 509203 = 2 * X := by rw [hX]; ring
    rw [e2] at hn; rw [e1] at ih
    obtain ⟨m, rfl, hm2⟩ := ev_of n (2 * X) hn (by omega)
    rcases Nat.even_or_odd m with hme | hmo
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even_iff_two_dvd.1 hme)] at hn; exact ih m (by have := Nat.totient_le m; omega)
    · rw [Nat.totient_mul (Nat.coprime_two_left.2 hmo), Nat.totient_two, one_mul] at hn
      have hm3 : 3 ≤ m := by obtain ⟨c, hc⟩ := hmo; omega
      have hlem := Nat.totient_le m
      have h4 : ¬4 ∣ m.totient := fun ⟨c, hc⟩ => by obtain ⟨d, hd⟩ := hmo; omega
      set p := m.minFac with hp; have hpp : p.Prime := Nat.minFac_prime (by omega)
      have hpodd : p ≠ 2 := fun h2 => (Nat.not_even_iff_odd.2 hmo) (even_iff_two_dvd.2 (h2 ▸ hp ▸ Nat.minFac_dvd m))
      obtain ⟨a, t, ht, hmt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hpp.one_lt.ne'
      have ht0 : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmt; omega
      have ha : a ≠ 0 := fun h0 => by rw [h0, pow_zero, one_mul] at hmt; exact ht (hmt ▸ Nat.minFac_dvd m)
      have hcop : Nat.Coprime (p ^ a) t := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hpp).2 ht)
      have hpa_e : 2 ∣ (p ^ a).totient := by
        rw [Nat.totient_prime_pow hpp (Nat.pos_of_ne_zero ha)]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by
          rcases hpp.eq_two_or_odd with h2 | h2
          · exact absurd h2 hpodd
          · omega)) _
      have ht1 : t = 1 := by
        by_contra ht1; have htodd : Odd t := (Nat.odd_mul.1 (hmt ▸ hmo)).2
        obtain ⟨u, hu⟩ := hpa_e; obtain ⟨v, hv⟩ := even_iff_two_dvd.1 (Nat.totient_even (by obtain ⟨c, hc⟩ := htodd; omega : 2 < t))
        exact h4 (by rw [hmt, Nat.totient_mul hcop]; exact ⟨u * v, by rw [hu, hv]; ring⟩)
      rw [ht1, mul_one] at hmt
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hmt, Nat.totient_prime_pow hpp (by omega), Nat.add_sub_cancel] at hn
      have key : p ^ b * (p + 1) = 2 * (2 * X) := by
        obtain ⟨c, hc⟩ : ∃ c, p = c + 1 := ⟨p - 1, by have := hpp.one_lt; omega⟩
        rw [hc] at hn ⊢; simp only [Nat.add_sub_cancel] at hn
        rw [show 2 * (c + 1) ^ (b + 1) = (c + 1) ^ b * c + (c + 1) ^ b * (c + 1 + 1) by ring] at hn
        generalize (c + 1) ^ b * c = A at hn; omega
      rcases b with _ | b
      · simp only [pow_zero, one_mul] at key
        have hcv := cov_ck; simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.mem_range] at hcv
        obtain ⟨q, hq, hq1⟩ := hcv.1 ((k + 1 + 1) % 24) (Nat.mod_lt _ (by norm_num))
        have hqb : 3 ≤ q ∧ q ≤ 241 := by simp only [covL, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
        have hq2 : (2 ^ (k + 1 + 1) * 509203) % q = 1 := by
          have e : 2 ^ (k + 1 + 1) * 509203 = (2 ^ 24) ^ ((k + 1 + 1) / 24) * (2 ^ ((k + 1 + 1) % 24) * 509203) := by
            conv_lhs => rw [← Nat.div_add_mod (k + 1 + 1) 24]
            rw [pow_add, pow_mul]; ring
          rw [e, Nat.mul_mod, Nat.pow_mod, hcv.2 q hq, one_pow, hq1, Nat.one_mod_eq_one.2 (by omega), one_mul, Nat.one_mod_eq_one.2 (by omega)]
        rw [e2, ← key] at hq2
        have hqp : q ∣ p := Nat.dvd_of_mod_eq_zero <| by
          have := Nat.mod_lt p (by omega : 0 < q)
          rcases Nat.lt_or_ge (p % q) (q - 1) with h7 | h7
          · have : (p + 1) % q = p % q + 1 := by rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)]; exact Nat.mod_eq_of_lt (by omega)
            omega
          · have : (p + 1) % q = 0 := by rw [Nat.add_mod, show p % q = q - 1 by omega, Nat.one_mod_eq_one.2 (by omega), Nat.sub_add_cancel (by omega), Nat.mod_self]
            omega
        rcases hpp.eq_one_or_self_of_dvd q hqp with h8 | h8 <;> omega
      · have hpd : p ∣ 2 ^ (k + 1 + 1) * 509203 := by rw [e2, ← key, pow_succ]; exact ⟨p ^ b * (p + 1), by ring⟩
        rcases (Nat.Prime.dvd_mul hpp).1 hpd with h9 | h9
        · exact hpodd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h9))
        · rw [(Nat.prime_dvd_prime_iff_eq hpp (by norm_num : Nat.Prime 509203)).1 h9] at key
          have key2 : 509203 ^ b * 509204 = 2 ^ (k + 1 + 1) := Nat.eq_of_mul_eq_mul_left (by norm_num) (calc
            509203 * (509203 ^ b * 509204) = 509203 ^ (b + 1) * (509203 + 1) := by ring
            _ = 2 * (2 * X) := key
            _ = 509203 * 2 ^ (k + 1 + 1) := by rw [hX]; ring)
          have hP : Nat.Prime 127301 := by norm_num
          have := (Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 (hP.dvd_of_dvd_pow (by rw [← key2]; exact ⟨509203 ^ b * 4, by ring⟩))
          norm_num at this
