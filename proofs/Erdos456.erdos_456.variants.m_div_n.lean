import FormalConjectures.ErdosProblems.«456»

open Nat Filter Finset

namespace OMA.E456
open Erdos456 (m)

private lemma exists_primes_prod_small (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ L < p) ∧ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ δ := by
  by_contra! H; apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := (L + 1 : ℝ) + (-Real.log δ)) (fun _ => by positivity) fun u => ?_
  classical
  let S : Finset ℕ := (u.image fun p : Nat.Primes => (p : ℕ)).filter (L < ·)
  have hS : ∀ p ∈ S, p.Prime ∧ L < p := fun p hp => by
    simp only [S, mem_filter, mem_image] at hp; obtain ⟨⟨q, _, rfl⟩, h⟩ := hp; exact ⟨q.2, h⟩
  have hexp : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ Real.exp (-(∑ p ∈ S, 1 / (p : ℝ))) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod (fun p hp => ?_) (fun p _ => by linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))])
    have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.pos
    linarith [(div_le_one (by linarith : (0 : ℝ) < p)).2 this]
  have h3 : ∑ p ∈ S, 1 / (p : ℝ) < -Real.log δ := by
    have := Real.log_lt_log hδ ((H S hS).trans_le hexp); rw [Real.log_exp] at this; linarith
  have hA : ∑ x ∈ u.filter (fun p : Nat.Primes => L < (p : ℕ)), 1 / ((x : ℕ) : ℝ) = ∑ p ∈ S, 1 / (p : ℝ) := by
    simp only [S]; rw [filter_image, sum_image]; intro a _ b _ h; exact Subtype.ext h
  have hB : ∑ x ∈ u.filter (fun p : Nat.Primes => ¬ L < (p : ℕ)), 1 / ((x : ℕ) : ℝ) ≤ L + 1 := calc
    _ ≤ ∑ _ ∈ u.filter (fun p : Nat.Primes => ¬ L < (p : ℕ)), (1 : ℝ) := sum_le_sum fun x _ =>
        (div_le_one (by exact_mod_cast x.2.pos)).2 (by exact_mod_cast x.2.one_lt.le)
    _ = (u.filter (fun p : Nat.Primes => ¬ L < (p : ℕ))).card := by simp
    _ ≤ ((range (L + 1)).card : ℝ) := by
        exact_mod_cast card_le_card_of_injOn (fun p : Nat.Primes => (p : ℕ))
          (fun x hx => by simp only [coe_filter, Set.mem_ofPred_eq] at hx; simp only [coe_range, Set.mem_Iio]; omega)
          (fun _ _ _ _ h => Subtype.ext h)
    _ = L + 1 := by simp
  rw [← sum_filter_add_sum_filter_not u (fun p : Nat.Primes => L < (p : ℕ)), hA]; linarith

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : φ (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hpa := hS a (mem_insert_self a s); have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hpa (hs p hp)).2 (by rintro rfl; exact ha hp)
    rw [Nat.totient_mul hcop, Nat.totient_prime hpa, ih hs]

private lemma card_coprime_range_le_real (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (X : ℕ) :
    (#{x ∈ range X | (∏ p ∈ S, p).Coprime x} : ℝ) ≤ X * ∏ p ∈ S, (1 - 1 / (p : ℝ)) + ∏ p ∈ S, (p : ℝ) := by
  set P := ∏ p ∈ S, p with hPdef
  have hP : 0 < P := prod_pos fun p hp => (hS p hp).pos
  have hmul : ∀ q : ℕ, #{x ∈ range (P * q) | P.Coprime x} = q * φ P := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : range (P * (q + 1)) = range (P * q) ∪ Ico (P * q) (P * q + P) := by
        rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.mul_succ]
      rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter (by rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _)),
        ih, Nat.filter_coprime_Ico_eq_totient]; ring
  have h1 : #{x ∈ range X | P.Coprime x} ≤ (X / P + 1) * φ P := by
    rw [← hmul]; refine card_le_card (filter_subset_filter _ fun x hx => ?_)
    simp only [mem_range] at hx ⊢; nlinarith [Nat.div_add_mod X P, Nat.mod_lt X hP]
  have h2 : (φ P : ℝ) = (P : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    rw [hPdef, totient_prod_primes S hS]; push_cast; rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (p : ℝ) ≠ 0 := by have := (hS p hp).pos; positivity
    rw [Nat.cast_sub (hS p hp).one_lt.le]; field_simp; push_cast; ring
  have h01 : ∀ p ∈ S, 0 ≤ 1 - 1 / (p : ℝ) := fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
    linarith [(div_le_one (by linarith : (0 : ℝ) < p)).2 this]
  have hprod_nonneg : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_nonneg h01
  have hprod_le : ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ 1 := prod_le_one h01 fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have h3 : ((X / P : ℕ) : ℝ) * P ≤ X := by exact_mod_cast Nat.div_mul_le_self X P
  calc (#{x ∈ range X | P.Coprime x} : ℝ) ≤ ((X / P + 1) * φ P : ℕ) := by exact_mod_cast h1
    _ = ((X / P : ℕ) : ℝ) * P * ∏ p ∈ S, (1 - 1 / (p : ℝ)) + P * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by push_cast; rw [h2]; ring
    _ ≤ X * ∏ p ∈ S, (1 - 1 / (p : ℝ)) + P * 1 := by gcongr
    _ = _ := by rw [show (P : ℝ) = ∏ p ∈ S, (p : ℝ) by rw [hPdef]; push_cast; rfl]; ring

private lemma two_pow_dvd_totient (k M : ℕ) (S : ℕ → Finset ℕ)
    (hodd : ∀ i < M, ∀ p ∈ S i, p.Prime ∧ 2 < p)
    (hdisj : ∀ i < M, ∀ j < M, i ≠ j → Disjoint (S i) (S j))
    (hrich : ∀ i < M, ∃ p ∈ S i, p ∣ k) : 2 ^ M ∣ φ k := by
  classical
  rcases eq_or_ne k 0 with rfl | hk; · simp
  choose! f hfS hfk using hrich
  have hinj : Set.InjOn f (range M : Set ℕ) := fun i hi j hj hij => by
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne; exact disjoint_left.1 (hdisj i hi j hj hne) (hfS i hi) (hij ▸ hfS j hj)
  have hT : (range M).image f ⊆ k.primeFactors := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp; rw [mem_range] at hi
    exact Nat.mem_primeFactors.2 ⟨(hodd i hi _ (hfS i hi)).1, hfk i hi, hk⟩
  have h1 : 2 ^ M ∣ ∏ i ∈ range M, (f i - 1) := by
    rw [show 2 ^ M = ∏ _ ∈ range M, 2 by simp]
    refine prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    rw [mem_range] at hi; obtain ⟨hp, h2⟩ := hodd i hi _ (hfS i hi)
    obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega); exact ⟨r, by omega⟩
  rw [← prod_image (f := fun p => p - 1) fun _ ha _ hb h => hinj ha hb h] at h1
  refine h1.trans ((prod_dvd_prod_of_subset _ _ _ hT).trans ?_)
  rw [Nat.totient_eq_prod_factorization hk, Finsupp.prod, Nat.support_factorization]
  exact prod_dvd_prod_of_dvd _ _ fun _ _ => Dvd.intro_left _ rfl

private lemma card_image_totient_small {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, ∀ X : ℕ, (#((range X).image φ) : ℝ) ≤ 2 * η * X + K := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 / η < 2 ^ M := pow_unbounded_of_one_lt _ (by norm_num)
  have hM' : (1 : ℝ) / 2 ^ M ≤ η := (div_le_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ hη).1 hM])
  have hex : ∀ m : ℕ, ∃ S : ℕ → Finset ℕ, ∃ L : ℕ,
      (∀ i < m, ∀ p ∈ S i, p.Prime ∧ 2 < p ∧ p ≤ L) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i < m, ∏ p ∈ S i, (1 - 1 / (p : ℝ)) ≤ η / (M + 1)) := fun m => by
    induction m with
    | zero => exact ⟨fun _ => ∅, 0, by simp, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨S, L, h1, h2, h3⟩ := ih
      obtain ⟨T, hT, hTp⟩ := exists_primes_prod_small (max L 2) (by positivity : 0 < η / (M + 1))
      refine ⟨fun i => if i < m then S i else T, max (max L 2) (T.sup id), ?_, ?_, ?_⟩
      · intro i hi p hp; dsimp only at hp; split_ifs at hp with him
        · obtain ⟨a, b, c⟩ := h1 i him p hp; exact ⟨a, b, c.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
        · obtain ⟨a, b⟩ := hT p hp; exact ⟨a, (le_max_right _ _).trans_lt b, (le_sup (f := id) hp).trans (le_max_right _ _)⟩
      · intro i hi j hj hij; dsimp only; by_cases him : i < m <;> by_cases hjm : j < m
        · simp only [him, hjm, if_true]; exact h2 i him j hjm hij
        · simp only [him, hjm, if_true, if_false]; exact disjoint_left.2 fun p hpS hpT => by have := (h1 i him p hpS).2.2; have := (hT p hpT).2; have := le_max_left L 2; omega
        · simp only [him, hjm, if_true, if_false]; exact disjoint_left.2 fun p hpT hpS => by have := (h1 j hjm p hpS).2.2; have := (hT p hpT).2; have := le_max_left L 2; omega
        · omega
      · intro i hi; dsimp only; split_ifs with him; exact h3 i him; exact hTp
  obtain ⟨S, L, h1, h2, h3⟩ := hex M
  refine ⟨1 + ∑ i ∈ range M, ∏ p ∈ S i, (p : ℝ), fun X => ?_⟩
  have hodd : ∀ i < M, ∀ p ∈ S i, p.Prime ∧ 2 < p := fun i hi p hp => ⟨(h1 i hi p hp).1, (h1 i hi p hp).2.1⟩
  have hsub : (range X).image φ ⊆ {v ∈ range X | 2 ^ M ∣ v} ∪
      (range M).biUnion fun i => ({x ∈ range X | (∏ p ∈ S i, p).Coprime x}).image φ := fun v hv => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv; rw [mem_range] at hk
    by_cases hr : ∀ i < M, ∃ p ∈ S i, p ∣ k
    · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 ((Nat.totient_le k).trans_lt hk), two_pow_dvd_totient k M S hodd h2 hr⟩)
    · push_neg at hr; obtain ⟨i, hi, hnd⟩ := hr
      exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_range.2 hi, mem_image.2 ⟨k, mem_filter.2 ⟨mem_range.2 hk,
        Nat.Coprime.prod_left fun p hp => (hodd i hi p hp).1.coprime_iff_not_dvd.2 (hnd p hp)⟩, rfl⟩⟩)
  have hE : #((range X).image φ) ≤ #{v ∈ range X | 2 ^ M ∣ v} + ∑ i ∈ range M, #{x ∈ range X | (∏ p ∈ S i, p).Coprime x} :=
    ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _)
  have hmul : #{v ∈ range X | 2 ^ M ∣ v} ≤ X / 2 ^ M + 1 := by
    have h := card_le_card_of_injOn (s := {v ∈ range X | 2 ^ M ∣ v}) (t := range (X / 2 ^ M + 1)) (· / 2 ^ M)
      (fun v hv => by simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hv; simp only [coe_range, Set.mem_Iio]; have := Nat.div_le_div_right (c := 2 ^ M) hv.1.le; omega)
      (fun a ha b hb h => by simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb; dsimp only at h; rw [← Nat.div_mul_cancel ha.2, ← Nat.div_mul_cancel hb.2, h])
    simpa using h
  have hmul' : (#{v ∈ range X | 2 ^ M ∣ v} : ℝ) ≤ η * X + 1 := by
    have hdiv : ((X / 2 ^ M : ℕ) : ℝ) ≤ (X : ℝ) / 2 ^ M := by simpa using Nat.cast_div_le (α := ℝ) (m := X) (n := 2 ^ M)
    have h' : (X : ℝ) / 2 ^ M ≤ η * X := by rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hM' (by positivity)
    have hm : (#{v ∈ range X | 2 ^ M ∣ v} : ℝ) ≤ ((X / 2 ^ M + 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at hm; linarith
  have hsum : (∑ i ∈ range M, (#{x ∈ range X | (∏ p ∈ S i, p).Coprime x} : ℝ)) ≤ ∑ i ∈ range M, (X * (η / (M + 1)) + ∏ p ∈ S i, (p : ℝ)) :=
    sum_le_sum fun i hi => by
      rw [mem_range] at hi; have := card_coprime_range_le_real (S i) (fun p hp => (h1 i hi p hp).1) X
      nlinarith [h3 i hi, show (0 : ℝ) ≤ X by positivity]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have hMη : (M : ℝ) * ((X : ℝ) * (η / (M + 1))) ≤ η * X := by
    rw [show (M : ℝ) * ((X : ℝ) * (η / (M + 1))) = (M / (M + 1)) * (η * X) by ring]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) (by positivity)).trans_eq (one_mul _)
  have hE' : (#((range X).image φ) : ℝ) ≤ (#{v ∈ range X | 2 ^ M ∣ v} : ℝ) + ∑ i ∈ range M, (#{x ∈ range X | (∏ p ∈ S i, p).Coprime x} : ℝ) := by exact_mod_cast hE
  linarith

private lemma bad_small (C : ℕ) : ∃ N0 : ℕ, ∀ N ≥ N0, (#{n ∈ range N | 0 < n ∧ m n < C * n} : ℝ) ≤ N / (C + 1) := by
  classical
  set η : ℝ := 1 / (4 * (C + 1) ^ 3) with hη_def
  obtain ⟨K, hK⟩ := card_image_totient_small (by positivity : 0 < η)
  refine ⟨⌈2 * (C + 1) * C * max K 0⌉₊, fun N hN => ?_⟩
  have hN' : 2 * (C + 1) * C * max K 0 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hbc : #{n ∈ range N | 0 < n ∧ m n < C * n} ≤ C * #((range (C * N)).image φ) := by
    have hsub : {n ∈ range N | 0 < n ∧ m n < C * n} ⊆ (range C).biUnion fun t => ((range (C * N)).image φ).image (· / t) := fun n hn => by
      simp only [mem_filter, mem_range] at hn; obtain ⟨hnN, hn0, hmC⟩ := hn
      have hdvd_self : n ∣ φ (n * n) := by
        have h := Nat.totient_gcd_mul_totient_mul n n; rw [Nat.gcd_self] at h
        exact ⟨φ n, by rw [mul_comm]; exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 hn0) (by rw [h]; ring)⟩
      obtain ⟨hk0, t, ht⟩ : 0 < m n ∧ n ∣ φ (m n) := Nat.sInf_mem (s := {k | 0 < k ∧ n ∣ φ k}) ⟨n * n, by positivity, hdvd_self⟩
      have htpos : 0 < t := by
        have := Nat.totient_pos.2 hk0
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simp at ht; omega
        · exact h
      have htC : t < C := Nat.lt_of_mul_lt_mul_left (by rw [← ht]; exact (Nat.totient_le _).trans_lt (by rw [mul_comm]; exact hmC))
      exact mem_biUnion.2 ⟨t, mem_range.2 htC, mem_image.2 ⟨φ (m n), mem_image.2 ⟨m n, mem_range.2 (hmC.trans_le (Nat.mul_le_mul_left _ hnN.le)), rfl⟩, by rw [ht, Nat.mul_div_cancel _ htpos]⟩⟩
    exact ((card_le_card hsub).trans card_biUnion_le).trans ((sum_le_sum fun _ _ => card_image_le).trans_eq (by simp))
  have h1 : (#{n ∈ range N | 0 < n ∧ m n < C * n} : ℝ) ≤ C * #((range (C * N)).image φ) := by exact_mod_cast hbc
  have h2 := hK (C * N); push_cast at h2
  have key1 : (C : ℝ) * (2 * η * (C * N)) ≤ N / (2 * (C + 1)) := by
    rw [show (C : ℝ) * (2 * η * (C * N)) = (C * C * N) / (2 * (C + 1) ^ 3) by rw [hη_def]; field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (C : ℝ) * C ≤ (C + 1) ^ 2 by nlinarith, show (0 : ℝ) ≤ N * (2 * (C + 1)) by positivity]
  have key2 : (C : ℝ) * K ≤ N / (2 * (C + 1)) := (le_div_iff₀ (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_left (le_max_left K 0) (by positivity : (0 : ℝ) ≤ C)])
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ C)
  linarith [show (N : ℝ) / (2 * (C + 1)) + N / (2 * (C + 1)) = N / (C + 1) by field_simp; ring]

end OMA.E456

open Nat Filter Finset Erdos456 OMA.E456 in
open scoped Classical in
theorem OMA.solution : type_of% @Erdos456.erdos_456.variants.m_div_n := by
  choose N0 hN0 using bad_small
  let N' (C : ℕ) := ∑ j ∈ range (C + 1), N0 j + C
  have hN'0 (C : ℕ) : N0 C ≤ N' C := by have := single_le_sum (f := N0) (fun _ _ => Nat.zero_le _) (by simp : C ∈ range (C + 1)); dsimp [N']; omega
  let A : Set ℕ := {n | ∀ C, N' C ≤ n → ¬ (0 < n ∧ m n < C * n)}
  refine ⟨A, Metric.tendsto_atTop.2 fun ε hε => ?_, tendsto_atTop.2 fun b => ?_⟩
  · obtain ⟨C0, hC0⟩ := exists_nat_one_div_lt hε
    refine ⟨max (N' C0) 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_of_max_le_right hN; have hNC0 : N' C0 ≤ N := le_of_max_le_left hN
    set c := Nat.findGreatest (fun C => N' C ≤ N) N
    have h0 : N' 0 ≤ N' C0 := Nat.add_le_add (sum_le_sum_of_subset (range_subset_range.2 (by omega))) (Nat.zero_le _)
    have hcspec : N' c ≤ N := Nat.findGreatest_spec (P := fun C => N' C ≤ N) (Nat.zero_le N) (h0.trans hNC0)
    have hcC0 : C0 ≤ c := Nat.le_findGreatest (by dsimp [N'] at hNC0; omega) hNC0
    have hcomp : #{n ∈ range N | n ∉ A} ≤ #{n ∈ range N | 0 < n ∧ m n < c * n} := card_le_card fun n hn => by
      simp only [mem_filter, mem_range, A, Set.mem_ofPred_eq] at hn ⊢; obtain ⟨hnN, hnA⟩ := hn
      push_neg at hnA; obtain ⟨C, hCn, hpos, hlt⟩ := hnA
      exact ⟨hnN, hpos, hlt.trans_le (Nat.mul_le_mul_right _ (Nat.le_findGreatest (by dsimp [N'] at hCn; omega) (by omega)))⟩
    have hcomp' : (#{n ∈ range N | n ∉ A} : ℝ) ≤ N / (C0 + 1) :=
      ((by exact_mod_cast hcomp : (#{n ∈ range N | n ∉ A} : ℝ) ≤ _).trans (hN0 c N ((hN'0 c).trans hcspec))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
          have : (C0 : ℝ) ≤ c := by exact_mod_cast hcC0
          linarith))
    have hcount : (count (· ∈ A) N : ℝ) = N - #{n ∈ range N | n ∉ A} := by
      have hsplit : count (· ∈ A) N + #{n ∈ range N | n ∉ A} = N := by
        rw [Nat.count_eq_card_filter_range]; simpa using card_filter_add_card_filter_not (s := range N) (· ∈ A)
      have : ((count (· ∈ A) N + #{n ∈ range N | n ∉ A} : ℕ) : ℝ) = N := by exact_mod_cast hsplit
      push_cast at this; linarith
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [Real.dist_eq, hcount, show ((N : ℝ) - #{n ∈ range N | n ∉ A}) / N - 1 = -(#{n ∈ range N | n ∉ A} / N) by field_simp; ring,
      abs_neg, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
    calc (#{n ∈ range N | n ∉ A} : ℝ) ≤ N / (C0 + 1) := hcomp'
      _ = 1 / (C0 + 1) * N := by ring
      _ < ε * N := by gcongr
  · rw [eventually_inf_principal]; set C := ⌈b⌉₊
    filter_upwards [eventually_ge_atTop (max (N' C) 1)] with n hn hnA
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hge : C * n ≤ m n := by by_contra hlt; push_neg at hlt; exact hnA C (le_of_max_le_left hn) ⟨hn1, hlt⟩
    rw [le_div_iff₀ (by exact_mod_cast hn1)]
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (by positivity)).trans (by exact_mod_cast hge)
