import OMAStatements.S_oeis_a401714
import Mathlib

section
open Finset

private def usigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter fun d => Nat.Coprime d (n / d), d
private def ssq (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter Squarefree, d
private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
private def Pq (q : ℕ) : Finset ℕ := (range q).filter Nat.Prime
private noncomputable def Nq (q : ℕ) : ℚ := ∏ p ∈ Pq q, (1 + 1 / (p : ℚ))
private noncomputable def Pt (t : ℕ) : ℕ := ∏ p ∈ Pq (Nat.nth Nat.Prime t), p
private noncomputable def Dt (t : ℕ) : ℚ := ∏ p ∈ Pq (Nat.nth Nat.Prime t), (1 + 1 / (p : ℚ))

private lemma n_eq_prod (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]; exact Nat.prod_factorization_pow_eq_self hn

private lemma somme_ge (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) + ∏ p ∈ n.primeFactors, (1 + p) ≤ usigma n + ssq n := by
  classical
  set S := n.primeFactors
  have pf_pp (t : Finset ℕ) (ht : t ⊆ S) : (∏ p ∈ t, p ^ n.factorization p).primeFactors = t := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hs := (subset_insert a s).trans ht; have haP := ht (mem_insert_self a s)
      have hpa := Nat.prime_of_mem_primeFactors haP
      have hea : n.factorization a ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hpa.ne_zero) (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero),
        Nat.primeFactors_pow _ hea, hpa.primeFactors, ih hs]; rfl
  refine Nat.add_le_add ?_ ?_
  · let g : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p ^ n.factorization p
    have himg := sum_image (s := S.powerset) (f := id) (g := g) (fun t ht u hu h => by
      have := congrArg Nat.primeFactors h
      rwa [pf_pp t (mem_powerset.mp ht), pf_pp u (mem_powerset.mp hu)] at this)
    dsimp only [id, g] at himg
    rw [prod_one_add, ← himg]
    refine sum_le_sum_of_subset fun d hd => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd; have ht' := mem_powerset.mp ht
    have hsp : g (S \ t) * g t = n := by simp only [g]; rw [prod_sdiff ht', n_eq_prod n hn]
    have hgt : g t ≠ 0 := fun h0 => hn (by rw [h0, mul_zero] at hsp; exact hsp.symm)
    rw [mem_filter, Nat.mem_divisors, show n / g t = g (S \ t) by rw [← hsp, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hgt)]]
    refine ⟨⟨⟨g (S \ t), by rw [mul_comm]; exact hsp.symm⟩, hn⟩, Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun r hr => ?_⟩
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (ht' hp)) (Nat.prime_of_mem_primeFactors (sdiff_subset hr))).mpr fun h => disjoint_left.mp disjoint_sdiff hp (h ▸ hr))
  · have himg := sum_image (s := S.powerset) (f := id) (g := fun t => ∏ p ∈ t, p) (fun t ht u hu h => by
      have := congrArg Nat.primeFactors h
      rwa [Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp),
        Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hu hp)] at this)
    dsimp only [id] at himg
    rw [prod_one_add, ← himg]
    refine sum_le_sum_of_subset fun d hd => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd; have ht' := mem_powerset.mp ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht' hp)
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨prod_primes_dvd n (fun p hp => (hpr p hp).prime) fun p hp => Nat.dvd_of_mem_primeFactors (ht' hp), hn⟩,
      squarefree_prod_of_pairwise_isCoprime (fun p hp r hr hne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr p hp) (hpr r hr)).mpr hne)) fun p hp => (hpr p hp).prime.squarefree⟩

private lemma prodQ_mono {s t : Finset ℕ} (h : s ⊆ t) {f : ℕ → ℚ} (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← prod_sdiff h]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := by simpa using prod_le_prod_of_subset_of_one_le (s := ∅) (t := t \ s) (f := f) (empty_subset _) (fun _ hi => by simp at hi) fun i hi _ => hf i (mem_sdiff.mp hi).1
  exact le_mul_of_one_le_left (prod_nonneg fun i hi => zero_le_one.trans (hf i (h hi))) h1

private def vp (p : ℕ) : ℕ → ℕ → ℕ | 0, _ => 0 | k + 1, a => if a ≠ 0 ∧ p ∣ a then vp p k (a / p) + 1 else 0

private lemma vp_eq (p : ℕ) (hp : p.Prime) : ∀ k a, a ≤ k → vp p k a = a.factorization p
  | 0, a, h => by obtain rfl : a = 0 := (by omega); simp [vp]
  | k + 1, a, h => by
    unfold vp; split_ifs with hc
    · have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hc.1) hp.one_lt
      rw [vp_eq p hp k (a / p) (by omega), Nat.factorization_div hc.2, Finsupp.coe_tsub, Pi.sub_apply, hp.factorization_self]
      have : 1 ≤ a.factorization p := (hp.dvd_iff_one_le_factorization hc.1).mp hc.2; omega
    · push Not at hc
      by_cases ha : a = 0
      · subst ha; simp
      · exact (Nat.factorization_eq_zero_of_not_dvd (hc ha)).symm

private def chk (q : ℕ) : Prop :=
  ∀ a ∈ range q, a = 0 ∨ 2 * a * ∏ p ∈ Pq q, p ≤ ∏ p ∈ Pq q, (1 + p ^ (1 + vp p a a)) + ∏ p ∈ Pq q, (1 + p)
private instance (q : ℕ) : Decidable (chk q) := by unfold chk; infer_instance
private lemma chk_all (q : ℕ) (hq73 : q ≤ 73) : chk q := by interval_cases q <;> decide

private lemma KI_small (S : Finset ℕ) (e : ℕ → ℕ) (q : ℕ) (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p)
    (hmin : ∀ p, p.Prime → p < q → p ∈ S) (hA : ∏ p ∈ S, p ^ (e p - 1) < q) (hq73 : q ≤ 73) :
    2 * ∏ p ∈ S, p ^ e p ≤ ∏ p ∈ S, (1 + p ^ e p) + ∏ p ∈ S, (1 + p) := by
  classical
  have h0S : Pq q ⊆ S := fun p hp => hmin p (mem_filter.mp hp).2 (mem_range.mp (mem_filter.mp hp).1)
  have hA0 : ∏ p ∈ Pq q, p ^ (e p - 1) < q := lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le' h0S fun p hp _ => Nat.one_le_pow _ _ (hS p hp).pos) hA
  have he1 : ∀ p ∈ S \ Pq q, e p = 1 := fun p hp => by
    obtain ⟨hpS, hpn⟩ := mem_sdiff.mp hp; have := he p hpS; by_contra hne
    have hle : p ≤ ∏ r ∈ S, r ^ (e r - 1) := (Nat.le_self_pow (by omega) p).trans (single_le_prod' (fun r hr => Nat.one_le_pow _ _ (hS r hr).pos) hpS)
    exact hpn (mem_filter.mpr ⟨mem_range.mpr (by omega), hS p hpS⟩)
  have hPrime : ∀ p ∈ Pq q, p.Prime := fun p hp => (mem_filter.mp hp).2
  set a := ∏ p ∈ Pq q, p ^ (e p - 1) with ha
  have hfa : ∀ p ∈ Pq q, e p - 1 = vp p a a := fun p hp => by
    rw [vp_eq p (hPrime p hp) a a le_rfl, ha, Nat.factorization_prod (fun r hr => pow_ne_zero _ (hPrime r hr).ne_zero), sum_apply', sum_eq_single p]
    · rw [(hPrime p hp).factorization_pow, Finsupp.single_eq_same]
    · intro r hr hrp; rw [(hPrime r hr).factorization_pow]; simp [hrp]
    · exact fun h => absurd hp h
  have hpos : 0 < a := prod_pos fun p hp => pow_pos (hPrime p hp).pos _
  rcases chk_all q hq73 a (mem_range.mpr hA0) with h0 | hc; · omega
  have hadd : ∀ p ∈ Pq q, e p - 1 + 1 = e p := fun p hp => Nat.sub_add_cancel (he p (h0S hp))
  have h0 : 2 * ∏ p ∈ Pq q, p ^ e p ≤ ∏ p ∈ Pq q, (1 + p ^ e p) + ∏ p ∈ Pq q, (1 + p) := by
    rw [show ∏ p ∈ Pq q, p ^ e p = a * ∏ p ∈ Pq q, p by rw [ha, ← prod_mul_distrib]; exact prod_congr rfl fun p hp => by rw [← pow_succ, hadd p hp],
      show ∏ p ∈ Pq q, (1 + p ^ e p) = ∏ p ∈ Pq q, (1 + p ^ (1 + vp p a a)) from prod_congr rfl fun p hp => by congr 2; have := hadd p hp; have := hfa p hp; omega, ← mul_assoc]
    exact hc
  rw [← prod_sdiff h0S, ← prod_sdiff (f := fun p => 1 + p ^ e p) h0S, ← prod_sdiff (f := fun p => 1 + p) h0S,
    show ∏ p ∈ S \ Pq q, p ^ e p = ∏ p ∈ S \ Pq q, p from prod_congr rfl fun p hp => by rw [he1 p hp, pow_one],
    show ∏ p ∈ S \ Pq q, (1 + p ^ e p) = ∏ p ∈ S \ Pq q, (1 + p) from prod_congr rfl fun p hp => by rw [he1 p hp, pow_one]]
  have hXY : ∏ p ∈ S \ Pq q, p ≤ ∏ p ∈ S \ Pq q, (1 + p) := prod_le_prod' fun p _ => Nat.le_add_left p 1
  calc 2 * ((∏ p ∈ S \ Pq q, p) * ∏ p ∈ Pq q, p ^ e p) = (∏ p ∈ S \ Pq q, p) * (2 * ∏ p ∈ Pq q, p ^ e p) := by ring
    _ ≤ (∏ p ∈ S \ Pq q, (1 + p)) * (∏ p ∈ Pq q, (1 + p ^ e p) + ∏ p ∈ Pq q, (1 + p)) := Nat.mul_le_mul hXY h0
    _ = _ := by ring

private lemma card_Pq_nth (t : ℕ) : (Pq (Nat.nth Nat.Prime t)).card = t := by
  rw [Pq, ← Nat.count_eq_card_filter_range]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime t

private lemma Pq_succ (t : ℕ) : Pq (Nat.nth Nat.Prime (t + 1)) = insert (Nat.nth Nat.Prime t) (Pq (Nat.nth Nat.Prime t)) := by
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self t)
  symm; refine eq_of_subset_of_card_le (fun p hp => ?_) (by rw [card_insert_of_notMem (by simp [Pq]), card_Pq_nth, card_Pq_nth])
  rcases mem_insert.mp hp with rfl | hp
  · exact mem_filter.mpr ⟨mem_range.mpr hlt, Nat.prime_nth_prime t⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h1).trans hlt), h2⟩

private lemma h_mono {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; simp only [harmonic, sum_range_add]
  linarith [(sum_nonneg (s := range k) fun _ _ => by positivity : (0 : ℚ) ≤ ∑ x ∈ range k, ((↑(m + x + 1) : ℚ))⁻¹)]

private lemma h_dbl (N : ℕ) (hN : 1 ≤ N) : harmonic N + 1 / 2 ≤ harmonic (2 * N) := by
  rw [two_mul]; simp only [harmonic, sum_range_add]; have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hle : ∑ _x ∈ range N, (1 / (2 * (N : ℚ))) ≤ ∑ x ∈ range N, ((↑(N + x + 1) : ℚ))⁻¹ := sum_le_sum fun x hx => by
    rw [one_div]; refine inv_anti₀ (by positivity) ?_; push_cast; have : (x : ℚ) + 1 ≤ N := (by exact_mod_cast (mem_range.mp hx : x + 1 ≤ N)); linarith
  rw [sum_const, card_range, nsmul_eq_mul, show (N : ℚ) * (1 / (2 * N)) = 1 / 2 by field_simp] at hle; linarith

private lemma star (t : ℕ) (ht : 10 ≤ t) : 4 * Dt t ≤ harmonic (Pt t) := by
  have h10 : Nat.nth Nat.Prime 10 = 31 := by rw [← (by decide : Nat.count Nat.Prime 31 = 10)]; exact Nat.nth_count (by norm_num)
  have hP31 : Pq 31 = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29} := by decide
  have hDt_le (k : ℕ) : Dt k ≤ ((k : ℚ) + 2) / 2 := by
    induction k with
    | zero => simp [Dt, Nat.nth_prime_zero_eq_two, show Pq 2 = ∅ by decide]
    | succ k ih =>
      rw [Dt, Pq_succ, prod_insert (by simp [Pq])]
      have hp : (k : ℚ) + 2 ≤ (Nat.nth Nat.Prime k : ℚ) := by exact_mod_cast Nat.add_two_le_nth_prime k
      calc (1 + 1 / (Nat.nth Nat.Prime k : ℚ)) * Dt k ≤ (1 + 1 / ((k : ℚ) + 2)) * (((k : ℚ) + 2) / 2) :=
              mul_le_mul (by gcongr) ih (prod_nonneg fun _ _ => by positivity) (by positivity)
        _ = (((k + 1 : ℕ) : ℚ) + 2) / 2 := by push_cast; field_simp; ring
  induction t, ht using Nat.le_induction with
  | base =>
    have hp2 (m : ℕ) : 1 + (m : ℚ) / 2 ≤ harmonic (2 ^ m) := by
      induction m with | zero => simp [harmonic] | succ m im => rw [pow_succ, mul_comm]; have := h_dbl (2 ^ m) Nat.one_le_two_pow; push_cast; linarith
    have hPt10 : Pt 10 = 6469693230 := by rw [Pt, h10, hP31]; rfl
    have h3 : 4 * Dt 10 ≤ 17 := by rw [Dt, h10, hP31]; repeat (rw [prod_insert (by decide)]); norm_num
    have h32 : (17 : ℚ) ≤ harmonic (2 ^ 32) := (by norm_num : (1 : ℚ) + ((32 : ℕ) : ℚ) / 2 = 17) ▸ hp2 32
    linarith [h32, h_mono (show 2 ^ 32 ≤ Pt 10 by rw [hPt10]; norm_num)]
  | succ t ht ih =>
    set p := Nat.nth Nat.Prime t with hpdef
    have hp31 : 31 ≤ p := by rw [hpdef, ← h10]; exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone ht
    have hpt : (t : ℚ) + 2 ≤ (p : ℚ) := by exact_mod_cast Nat.add_two_le_nth_prime t
    have hPt : 1 ≤ Pt t := Nat.succ_le_of_lt (prod_pos fun _ hq => (mem_filter.mp hq).2.pos)
    have hD := hDt_le t
    rw [Dt, Pt, Pq_succ, prod_insert (by simp [Pq]), prod_insert (by simp [Pq])]
    change 4 * ((1 + 1 / (p : ℚ)) * Dt t) ≤ harmonic (p * Pt t)
    have hstep : 4 * ((1 + 1 / (p : ℚ)) * Dt t) ≤ 4 * Dt t + 2 := by
      have hpq : (0 : ℚ) < p := by positivity
      have : 4 * Dt t / p ≤ 2 := (div_le_iff₀ hpq).mpr (by linarith)
      rw [show 4 * ((1 + 1 / (p : ℚ)) * Dt t) = 4 * Dt t + 4 * Dt t / p by field_simp]; linarith
    have h16 : harmonic (Pt t) + 2 ≤ harmonic (16 * Pt t) := by
      have a := h_dbl (Pt t) hPt; have b := h_dbl (2 * Pt t) (by omega)
      have c := h_dbl (2 * (2 * Pt t)) (by omega); have d := h_dbl (2 * (2 * (2 * Pt t))) (by omega)
      rw [show 2 * (2 * (2 * (2 * Pt t))) = 16 * Pt t by ring] at d; linarith
    linarith [h_mono (Nat.mul_le_mul_right (Pt t) (show 16 ≤ p by omega))]

private lemma Nq_ge_harm (q : ℕ) : harmonic (q - 1) / 2 ≤ Nq q := by
  classical
  let SQ (x : ℕ) := (Icc 1 x).filter Squarefree
  have h1 : ∑ d ∈ SQ (q - 1), 1 / (d : ℚ) ≤ Nq q := by
    unfold Nq; rw [prod_one_add]
    have hpr : ∀ d ∈ SQ (q - 1), ∏ p ∈ d.primeFactors, p = d := fun d hd => Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
    have hval : ∀ d ∈ SQ (q - 1), 1 / (d : ℚ) = ∏ p ∈ d.primeFactors, 1 / (p : ℚ) := fun d hd => by
      conv_lhs => rw [← hpr d hd]
      rw [Nat.cast_prod, one_div, ← prod_inv_distrib]; simp [one_div]
    rw [sum_congr rfl hval, ← sum_image (f := fun t : Finset ℕ => ∏ p ∈ t, 1 / (p : ℚ))
      (fun d hd d' hd' h => by rw [← hpr d hd, ← hpr d' hd']; exact congrArg (fun t => ∏ p ∈ t, p) h)]
    refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => prod_nonneg fun _ _ => by positivity
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ht; rw [mem_powerset]
    intro p hp; have hdx := mem_Icc.mp (mem_filter.mp hd).1; have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
  have h2 : harmonic (q - 1) ≤ 2 * ∑ d ∈ SQ (q - 1), 1 / (d : ℚ) := by
    rw [harmonic_eq_sum_Icc]
    choose! φ hφ using fun n (hn : n ∈ Icc 1 (q - 1)) => show ∃ ab : ℕ × ℕ, 0 < ab.1 ∧ 0 < ab.2 ∧ ab.2 ^ 2 * ab.1 = n ∧ Squarefree ab.1 from by
      obtain ⟨a, b, ha, hb, h, hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by have := (mem_Icc.mp hn).1; omega)
      exact ⟨(a, b), ha, hb, h, hs⟩
    have hval : ∀ n ∈ Icc 1 (q - 1), ((n : ℚ))⁻¹ = 1 / (((φ n).1 : ℚ) * ((φ n).2 : ℚ) ^ 2) := fun n hn => by
      have e' : (n : ℚ) = ((φ n).2 : ℚ) ^ 2 * ((φ n).1 : ℚ) := by exact_mod_cast (hφ n hn).2.2.1.symm
      rw [e', one_div]; ring
    rw [sum_congr rfl hval, ← sum_image (f := fun ab : ℕ × ℕ => 1 / ((ab.1 : ℚ) * (ab.2 : ℚ) ^ 2))
      (fun n hn m hm h => by rw [← (hφ n hn).2.2.1, ← (hφ m hm).2.2.1, h])]
    have hsub : (Icc 1 (q - 1)).image φ ⊆ SQ (q - 1) ×ˢ Icc 1 (q - 1) := fun ab hab => by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hab; obtain ⟨ha, hb, e, hs⟩ := hφ n hn; have hnx := mem_Icc.mp hn
      have h1' : (φ n).1 ≤ n := (Nat.le_mul_of_pos_left _ (by positivity)).trans_eq e
      have h2' : (φ n).2 ≤ n := by nlinarith
      simp only [mem_product, SQ, mem_filter, mem_Icc]; exact ⟨⟨⟨ha, by omega⟩, hs⟩, hb, by omega⟩
    have hsq : ∑ b ∈ Icc 1 (q - 1), 1 / (b : ℚ) ^ 2 ≤ 2 := by
      have h := sum_Ioo_inv_sq_le (α := ℚ) 0 (q - 1 + 1)
      rw [show Ioo 0 (q - 1 + 1) = Icc 1 (q - 1) by ext; simp; omega] at h; simpa [one_div] using h
    calc _ ≤ ∑ ab ∈ SQ (q - 1) ×ˢ Icc 1 (q - 1), 1 / ((ab.1 : ℚ) * (ab.2 : ℚ) ^ 2) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ a ∈ SQ (q - 1), 1 / (a : ℚ)) * ∑ b ∈ Icc 1 (q - 1), 1 / (b : ℚ) ^ 2 := by
          rw [sum_product, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (one_div_mul_one_div _ _).symm
      _ ≤ (∑ a ∈ SQ (q - 1), 1 / (a : ℚ)) * 2 := mul_le_mul_of_nonneg_left hsq (sum_nonneg fun _ _ => by positivity)
      _ = _ := by ring
  linarith

private def L992 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991]

private lemma hL992 : ∀ p ∈ L992, p.Prime := fun p hp => by
  have h : L992.all (fun p => decide p.Prime) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private lemma lprod_eq (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) :
    (L.map fun p : ℕ => 1 + 1 / (p : ℚ)).prod = ((L.map Nat.succ).prod : ℚ) / (L.prod : ℚ) := by
  induction L with
  | nil => simp
  | cons p t ih =>
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hL p (List.mem_cons_self ..)).ne'
    have ht : (t.prod : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (List.prod_ne_zero fun h0 => (hL 0 (List.mem_cons_of_mem _ h0)).ne' rfl)
    simp only [List.map_cons, List.prod_cons, ih fun q hq => hL q (List.mem_cons_of_mem _ hq), Nat.cast_mul, Nat.cast_succ]
    field_simp

private lemma hL992_nd : L992.Nodup := by decide +kernel

private lemma sm_case (t b y : ℕ) (hb : b.Prime) (hc : Nat.count Nat.Prime b = t)
    (hR : Pq b = (L992.filter (· < b)).toFinset)
    (hnum : 2 * ((L992.filter (· < b)).map Nat.succ).prod * (L992.filter (· < y)).prod ≤ ((L992.filter (· < y)).map Nat.succ).prod * (L992.filter (· < b)).prod)
    (q : ℕ) (hq : y ≤ q) : 2 * Dt t ≤ Nq q := by
  let R := L992.filter (· < b); let L := L992.filter (· < y)
  have hRp : ∀ p ∈ R, 0 < p := fun p hp => (hL992 p (List.mem_filter.mp hp).1).pos
  have hLp : ∀ p ∈ L, 0 < p := fun p hp => (hL992 p (List.mem_filter.mp hp).1).pos
  have hRd : (0 : ℚ) < R.prod := Nat.cast_pos.mpr (List.prod_pos hRp)
  have hLd : (0 : ℚ) < L.prod := Nat.cast_pos.mpr (List.prod_pos hLp)
  have h1 : 2 * Dt t ≤ (L.map fun p : ℕ => 1 + 1 / (p : ℚ)).prod := by
    rw [Dt, ← hc, Nat.nth_count hb, hR, List.prod_toFinset _ (hL992_nd.filter _), lprod_eq R hRp, lprod_eq L hLp, ← mul_div_assoc, div_le_div_iff₀ hRd hLd]
    exact_mod_cast hnum
  refine h1.trans ((by rw [← List.prod_toFinset _ (hL992_nd.filter _)]; exact prodQ_mono (fun p hp => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      exact mem_filter.mpr ⟨mem_range.mpr (of_decide_eq_true h2), hL992 p h1⟩) fun p _ => by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity] : _ ≤ Nq y).trans
    (prodQ_mono (fun p hp => by obtain ⟨h1, h2⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h1).trans_le hq), h2⟩)
      fun p _ => by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity]))

private lemma K_num (t q : ℕ) (hq : 73 < q) (h : Pt t < q) : 2 * Dt t ≤ Nq q := by
  rcases le_or_gt t 9 with h9 | h9
  · have pt_v (k b : ℕ) (hb : b.Prime) (hc : Nat.count Nat.Prime b = k) (hR : Pq b = (L992.filter (· < b)).toFinset) :
        Pt k = (L992.filter (· < b)).prod := by rw [Pt, ← hc, Nat.nth_count hb, hR, List.prod_toFinset _ (hL992_nd.filter _)]; simp
    interval_cases t
    · exact sm_case 0 2 74 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · exact sm_case 1 3 74 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · exact sm_case 2 5 74 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · exact sm_case 3 7 74 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · rw [pt_v 4 11 (by norm_num) (by decide) (by decide), show (L992.filter (· < 11)).prod = 210 by decide] at h
      exact sm_case 4 11 150 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · rw [pt_v 5 13 (by norm_num) (by decide) (by decide), show (L992.filter (· < 13)).prod = 2310 by decide] at h
      exact sm_case 5 13 234 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · rw [pt_v 6 17 (by norm_num) (by decide) (by decide), show (L992.filter (· < 17)).prod = 30030 by decide] at h
      exact sm_case 6 17 368 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · rw [pt_v 7 19 (by norm_num) (by decide) (by decide), show (L992.filter (· < 19)).prod = 510510 by decide] at h
      exact sm_case 7 19 522 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · rw [pt_v 8 23 (by norm_num) (by decide) (by decide), show (L992.filter (· < 23)).prod = 9699690 by decide] at h
      exact sm_case 8 23 734 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
    · rw [pt_v 9 29 (by norm_num) (by decide) (by decide), show (L992.filter (· < 29)).prod = 223092870 by decide] at h
      exact sm_case 9 29 992 (by norm_num) (by decide) (by decide) (by decide +kernel) q (by omega)
  · linarith [star t (by omega), h_mono (show Pt t ≤ q - 1 by omega), Nq_ge_harm q]

private lemma KI_large (S : Finset ℕ) (e : ℕ → ℕ) (q : ℕ) (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p)
    (hmin : ∀ p, p.Prime → p < q → p ∈ S) (hA : ∏ p ∈ S, p ^ (e p - 1) < q) (hq73 : 73 < q) :
    2 * ∏ p ∈ S, p ^ e p ≤ ∏ p ∈ S, (1 + p ^ e p) := by
  classical
  set T := S.filter fun p => 2 ≤ e p
  have hTS : T ⊆ S := filter_subset _ _
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hS p (hTS hp)
  have hTprod : ∏ p ∈ T, p < q := lt_of_le_of_lt ((prod_le_prod' fun p hp => Nat.le_self_pow (by have := (mem_filter.mp hp).2; omega) p).trans
    (prod_le_prod_of_subset_of_one_le' hTS fun p hp _ => Nat.one_le_pow _ _ (hS p hp).pos)) hA
  have hTq : T ⊆ Pq q := fun p hp => mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (single_le_prod' (fun i hi => (hTp i hi).one_le) hp) hTprod), hTp p hp⟩
  set b := Nat.nth Nat.Prime T.card; set R := Pq b
  have hk : (T \ R).card = (R \ T).card := card_sdiff_comm (card_Pq_nth T.card).symm
  have hTR : ∀ p ∈ T \ R, b ≤ p := fun p hp => by obtain ⟨hpT, hpR⟩ := mem_sdiff.mp hp; by_contra h; push Not at h; exact hpR (mem_filter.mpr ⟨mem_range.mpr h, hTp p hpT⟩)
  have hRT : ∀ r ∈ R \ T, r < b := fun r hr => mem_range.mp (mem_filter.mp (mem_sdiff.mp hr).1).1
  have hord1 : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ Dt T.card := by
    have hbq : (0 : ℚ) < b := Nat.cast_pos.mpr (Nat.prime_nth_prime T.card).pos
    have h1 : ∏ p ∈ T \ R, (1 + 1 / (p : ℚ)) ≤ (1 + 1 / (b : ℚ)) ^ (R \ T).card := by rw [← hk, ← prod_const]; gcongr with p hp; exact_mod_cast hTR p hp
    have h2 : (1 + 1 / (b : ℚ)) ^ (R \ T).card ≤ ∏ r ∈ R \ T, (1 + 1 / (r : ℚ)) := by
      rw [← prod_const]; gcongr with r hr
      · exact_mod_cast (mem_filter.mp (mem_sdiff.mp hr).1).2.pos
      · exact_mod_cast (hRT r hr).le
    calc _ = (∏ p ∈ T ∩ R, (1 + 1 / (p : ℚ))) * ∏ p ∈ T \ R, (1 + 1 / (p : ℚ)) := (prod_inter_mul_prod_sdiff T R _).symm
      _ ≤ (∏ p ∈ T ∩ R, (1 + 1 / (p : ℚ))) * ∏ r ∈ R \ T, (1 + 1 / (r : ℚ)) := mul_le_mul_of_nonneg_left (h1.trans h2) (prod_nonneg fun _ _ => by positivity)
      _ = Dt T.card := by rw [inter_comm, prod_inter_mul_prod_sdiff]; rfl
  have hord2 : Pt T.card ≤ ∏ p ∈ T, p := by
    have h1 : ∏ r ∈ R \ T, r ≤ b ^ (T \ R).card := by rw [hk, ← prod_const]; exact prod_le_prod' fun r hr => (hRT r hr).le
    have h2 : b ^ (T \ R).card ≤ ∏ p ∈ T \ R, p := by rw [← prod_const]; exact prod_le_prod' fun p hp => hTR p hp
    calc Pt T.card = (∏ p ∈ R ∩ T, p) * ∏ p ∈ R \ T, p := (prod_inter_mul_prod_sdiff R T _).symm
      _ ≤ (∏ p ∈ R ∩ T, p) * ∏ p ∈ T \ R, p := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = _ := by rw [inter_comm, prod_inter_mul_prod_sdiff]
  have hK : (2 : ℚ) ≤ ∏ p ∈ Pq q \ T, (1 + 1 / (p : ℚ)) := le_of_mul_le_mul_right
    (by have hsp : (∏ p ∈ Pq q \ T, (1 + 1 / (p : ℚ))) * ∏ p ∈ T, (1 + 1 / (p : ℚ)) = Nq q := prod_sdiff hTq
        rw [hsp]; linarith [hord1, K_num T.card q hq73 (hord2.trans_lt hTprod)]) (prod_pos fun _ _ => by positivity)
  have hsub : Pq q \ T ⊆ S \ T := fun p hp => by obtain ⟨h1, h2⟩ := mem_sdiff.mp hp; obtain ⟨hr, hpr⟩ := mem_filter.mp h1; exact mem_sdiff.mpr ⟨hmin p hpr (mem_range.mp hr), h2⟩
  have he1 : ∀ p ∈ S \ T, e p = 1 := fun p hp => by obtain ⟨h1, h2⟩ := mem_sdiff.mp hp; have := he p h1; by_contra hne; exact h2 (mem_filter.mpr ⟨h1, by omega⟩)
  have hppos : ∀ p ∈ S, (0 : ℚ) < (p : ℚ) ^ e p := fun p hp => by have := (hS p hp).pos; positivity
  have heq_st : ∏ p ∈ S \ T, (1 + 1 / (p : ℚ)) = ∏ p ∈ S \ T, (1 + 1 / (p : ℚ) ^ e p) := prod_congr rfl fun p hp => by rw [he1 p hp, pow_one]
  have key : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p) :=
    hK.trans <| (prodQ_mono hsub fun p _ => by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity]).trans <|
      heq_st.le.trans <| prodQ_mono sdiff_subset fun p _ => by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) ^ e p by positivity]
  have hfac : ∏ p ∈ S, (1 + (p : ℚ) ^ e p) = (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)) * ∏ p ∈ S, (p : ℚ) ^ e p := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun p hp => by have := (hppos p hp).ne'; field_simp; ring
  exact_mod_cast (show (2 : ℚ) * ∏ p ∈ S, (p : ℚ) ^ e p ≤ ∏ p ∈ S, (1 + (p : ℚ) ^ e p) by rw [hfac]; exact mul_le_mul_of_nonneg_right key (prod_pos hppos).le)

private theorem main_ineq (n : ℕ) (hn : 0 < n) (q : ℕ) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hmin : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hA : n / rad n < q) : 2 * n ≤ usigma n + ssq n := by
  have hn0 : n ≠ 0 := hn.ne'
  have hS : ∀ p ∈ n.primeFactors, p.Prime := fun _ => Nat.prime_of_mem_primeFactors
  have he : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hdr : n / rad n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
    have hsp : (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * rad n = n := by
      rw [rad, ← prod_mul_distrib]; conv_rhs => rw [← n_eq_prod n hn0]
      exact prod_congr rfl fun p hp => by rw [← pow_succ, Nat.sub_add_cancel (he p hp)]
    exact Nat.div_eq_of_eq_mul_left (prod_pos fun p hp => (hS p hp).pos) hsp.symm
  rw [hdr] at hA
  have hmin' : ∀ p, p.Prime → p < q → p ∈ n.primeFactors := fun p hp hpq => Nat.mem_primeFactors.mpr ⟨hp, hmin p hp hpq, hn0⟩
  have hKI : 2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p ≤ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) + ∏ p ∈ n.primeFactors, (1 + p) :=
    (le_or_gt q 73).elim (KI_small _ _ _ hS he hmin' hA) (fun h => le_add_right (KI_large _ _ _ hS he hmin' hA h))
  rw [n_eq_prod n hn0] at hKI; exact hKI.trans (somme_ge n hn0)

end

theorem OMA.solution : type_of% @OMA.S_oeis_a401714.main := fun n hn => by
  unfold OMA.S_oeis_a401714.a401714 OMA.S_oeis_a401714.a401715
  by_cases h : OMA.S_oeis_a401714.A003557 n < OMA.S_oeis_a401714.A053669 n
  · rw [if_pos h, if_pos]
    have hex : ∃ p, p.Prime ∧ ¬ p ∣ n := by obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1); exact ⟨p, hp2, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
    have hq := Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬ p ∣ n}) hex
    exact main_ineq n (by omega) (OMA.S_oeis_a401714.A053669 n) hq.1 hq.2 (fun p hp hpq => by_contra fun hd => not_le.mpr hpq (Nat.sInf_le ⟨hp, hd⟩)) h
  · rw [if_neg h]; exact Nat.zero_le _
