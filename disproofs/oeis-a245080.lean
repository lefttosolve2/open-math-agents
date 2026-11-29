import OMAStatements.S_oeis_a245080

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Filter Finset

namespace OMA.S_oeis_a245080.Disproof

private lemma card_Ioc_filter_dvd (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 N).filter (fun n => d ∣ n)).card = N / d := by
  have hbij : ((Finset.Ioc 0 N).filter (fun n => d ∣ n)).card = (Finset.Ioc 0 (N / d)).card := by
    symm
    refine Finset.card_bij (fun k _ => d * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨Nat.mul_pos hd hk.1, ?_⟩, dvd_mul_right d k⟩
      calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hk.2
        _ ≤ N := Nat.mul_div_le N d
    · intro k₁ _ k₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      rcases hn.2 with ⟨k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_Ioc]
      refine ⟨Nat.pos_of_mul_pos_left hn.1.1, ?_⟩
      exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hn.1.2)
  rw [hbij, Nat.card_Ioc, Nat.sub_zero]

private lemma list_length_eq_sum_count {α : Type*} [DecidableEq α] (l : List α) :
    l.length = ∑ x ∈ l.toFinset, l.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ t
    · have hto : (a :: t).toFinset = t.toFinset := by
        ext x; simp [List.mem_toFinset, ha]
      rw [List.length_cons, ih, hto]
      have hcnt : ∀ x ∈ t.toFinset, (a :: t).count x = t.count x + if a = x then 1 else 0 := by
        intro x _
        by_cases hax : a = x
        · subst hax; simp [List.count_cons_self]
        · rw [List.count_cons_of_ne hax, if_neg hax, add_zero]
      rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib]
      have ha' : a ∈ t.toFinset := List.mem_toFinset.mpr ha
      simp [ha']
    · have ha' : a ∉ t.toFinset := by simpa [List.mem_toFinset] using ha
      have hto : (a :: t).toFinset = insert a t.toFinset := by
        ext x; simp [List.mem_toFinset]
      rw [List.length_cons, ih, hto, Finset.sum_insert ha']
      have hca : (a :: t).count a = 1 := by
        rw [List.count_cons_self, List.count_eq_zero.mpr ha]
      have hct : ∀ x ∈ t.toFinset, (a :: t).count x = t.count x := by
        intro x hx
        have hne : a ≠ x := fun h => ha' (h ▸ hx)
        rw [List.count_cons_of_ne hne]
      rw [hca, Finset.sum_congr rfl hct, add_comm]

private lemma factorization_list_prod {l : List ℕ} (hl : ∀ q ∈ l, q.Prime) (p : ℕ) :
    l.prod.factorization p = l.count p := by
  induction l with
  | nil => simp
  | cons q t ih =>
    have hq : q.Prime := hl q List.mem_cons_self
    have ht : ∀ r ∈ t, r.Prime := fun r hr => hl r (List.mem_cons_of_mem q hr)
    have ht0 : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => (ht 0 h0).ne_zero rfl)
    rw [List.prod_cons, Nat.factorization_mul hq.ne_zero ht0, Finsupp.add_apply, ih ht, hq.factorization]
    by_cases hqp : q = p
    · subst hqp; simp [List.count_cons_self, add_comm]
    · simp [hqp, List.count_cons_of_ne hqp]

private lemma omega_diff_eq_double_sum {n N : ℕ} (hn : n ∈ Finset.Ioc 0 N) :
    n.primeFactorsList.length - n.primeFactors.card =
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 2 N, if p ^ k ∣ n then 1 else 0 := by
  simp only [Finset.mem_Ioc] at hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.1
  have hto : n.primeFactorsList.toFinset = n.primeFactors := by
    ext p
    simp [Nat.mem_primeFactors, hn0]
  have hlen : n.primeFactorsList.length = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [list_length_eq_sum_count, hto]
    refine Finset.sum_congr rfl ?_
    intro p _
    have hprod := factorization_list_prod (l := n.primeFactorsList)
      (fun q hq => Nat.prime_of_mem_primeFactorsList hq) p
    rw [Nat.prod_primeFactorsList hn0] at hprod
    exact hprod.symm
  have hsub : n.primeFactorsList.length - n.primeFactors.card =
      ∑ p ∈ n.primeFactors, (n.factorization p - 1) := by
    have hcard : n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
    have hsum_add : (∑ p ∈ n.primeFactors, (n.factorization p - 1)) + n.primeFactors.card =
        n.primeFactorsList.length := by
      rw [hlen, hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hpos : 1 ≤ n.factorization p := by
        have hne : n.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hp
        omega
      omega
    omega
  rw [hsub]
  have hsubset : n.primeFactors ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.two_le, le_trans (Nat.le_of_dvd hn.1 hp_dvd) hn.2⟩, hp_prime⟩
  rw [Finset.sum_subset hsubset]
  · refine Finset.sum_congr rfl ?_
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hfp_le : n.factorization p ≤ N := by
      have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
      have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
        Nat.pow_le_pow_left hp.2.two_le _
      have h3 : p ^ (n.factorization p) ≤ n :=
        Nat.le_of_dvd hn.1 (Nat.ordProj_dvd n p)
      omega
    have hfilt : (Finset.Icc 2 N).filter (fun k => p ^ k ∣ n) = Finset.Icc 2 (n.factorization p) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, hp.2.pow_dvd_iff_le_factorization hn0]
      omega
    rw [Finset.sum_boole, Nat.cast_id, hfilt, Nat.card_Icc]
    omega
  · intro p _ hpnot
    have hzero : n.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hpnot
    omega

private lemma sum_inv_pow_le {x : ℝ} (hx : 2 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / x ^ k ≤ 1 / (x * (x - 1)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (0 : ℝ) < x - 1 := by linarith
  by_cases hN : N < 2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hN
    set M := N - 1
    have hbij : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / x ^ k =
        ∑ j ∈ Finset.range M, (1 : ℝ) / x ^ (j + 2) := by
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 2, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hk' : k - 2 + 2 = k := by omega
        rw [hk']
    rw [hbij]
    have hterm : ∀ j : ℕ, (1 : ℝ) / x ^ (j + 2) =
        (1 / (x - 1)) * ((1 : ℝ) / x ^ (j + 1) - (1 : ℝ) / x ^ (j + 2)) := by
      intro j
      have hxp : x ^ (j + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hx0)
      have hx1' : x - 1 ≠ 0 := ne_of_gt hx1
      have hpow : x ^ (j + 2) = x ^ (j + 1) * x := by ring
      rw [hpow]
      field_simp [hxp, hx1', ne_of_gt hx0]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    have htele : ∑ j ∈ Finset.range M, ((1 : ℝ) / x ^ (j + 1) - (1 : ℝ) / x ^ (j + 2)) =
        (1 : ℝ) / x ^ 1 - (1 : ℝ) / x ^ (M + 1) := by
      simpa using (Finset.sum_range_sub' (fun j => (1 : ℝ) / x ^ (j + 1)) M)
    rw [htele]
    have hle : (1 : ℝ) / x ^ 1 - (1 : ℝ) / x ^ (M + 1) ≤ 1 / x := by
      have : (0 : ℝ) ≤ (1 : ℝ) / x ^ (M + 1) := by positivity
      simp only [pow_one]
      linarith
    calc (1 / (x - 1)) * ((1 : ℝ) / x ^ 1 - (1 : ℝ) / x ^ (M + 1))
        ≤ (1 / (x - 1)) * (1 / x) := by gcongr
      _ = 1 / (x * (x - 1)) := by rw [one_div_mul_one_div, mul_comm]

private lemma sum_inv_mul_pred_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 := by
  by_cases hN : N < 2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · push Not at hN
    set M := N - 1
    have hbij : ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
        ∑ j ∈ Finset.range M, ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 2, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have h1 : ((m - 2 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : m - 2 + 1 = m - 1 := by omega
          rw [this, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have h2 : ((m - 2 + 2 : ℕ) : ℝ) = (m : ℝ) := by
          have : m - 2 + 2 = m := by omega
          rw [this]
        rw [h1, h2]
        have hm0 : (m : ℝ) ≠ 0 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
          linarith
        have hm1 : (m : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
          linarith
        field_simp [hm0, hm1]
        ring
    rw [hbij]
    have htele : ∑ j ∈ Finset.range M, ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) =
        (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) - (1 : ℝ) / ((M + 1 : ℕ) : ℝ) :=
      Finset.sum_range_sub' (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) M
    rw [htele]
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / ((M + 1 : ℕ) : ℝ) := by positivity
    norm_num
    linarith

/-- Lemma 1: First moment of `Ω(n) - ω(n)` is at most `N`. -/
private lemma first_moment_omega_diff (N : ℕ) :
    ((∑ n ∈ Finset.Ioc 0 N, (n.primeFactorsList.length - n.primeFactors.card) : ℕ) : ℝ) ≤ (N : ℝ) := by
  have h1 : ∑ n ∈ Finset.Ioc 0 N, (n.primeFactorsList.length - n.primeFactors.card) =
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 N, N / p ^ k := by
    calc ∑ n ∈ Finset.Ioc 0 N, (n.primeFactorsList.length - n.primeFactors.card)
        = ∑ n ∈ Finset.Ioc 0 N, ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 2 N, if p ^ k ∣ n then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro n hn; exact omega_diff_eq_double_sum hn
      _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ n ∈ Finset.Ioc 0 N,
            ∑ k ∈ Finset.Icc 2 N, if p ^ k ∣ n then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 N,
            ∑ n ∈ Finset.Ioc 0 N, if p ^ k ∣ n then 1 else 0 := by
          refine Finset.sum_congr rfl ?_
          intro p _; exact Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 N, N / p ^ k := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          simp only [Finset.mem_filter] at hp
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.sum_boole, Nat.cast_id]
          exact card_Ioc_filter_dvd N (p ^ k) (pow_pos hp.2.pos k)
  rw [h1, Nat.cast_sum]
  calc ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ((∑ k ∈ Finset.Icc 2 N, N / p ^ k : ℕ) : ℝ)
      = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 N, ((N / p ^ k : ℕ) : ℝ) := by
        simp [Nat.cast_sum]
    _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 N, (N : ℝ) / ((p : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
        have hle := Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ k)
        simpa [Nat.cast_pow] using hle
    _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (N : ℝ) * ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [Finset.mem_filter] at hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
        gcongr
        exact sum_inv_pow_le hp2 N
    _ = (N : ℝ) * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Icc 2 N)) ?_
        intro m hm _
        simp only [Finset.mem_Icc] at hm
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        positivity
    _ ≤ (N : ℝ) * 1 := by
        gcongr
        exact sum_inv_mul_pred_le N
    _ = (N : ℝ) := mul_one _

/-- Markov bound on `K ≤ Ω(n) - ω(n)`. -/
private lemma card_large_omega_diff_le (N K : ℕ) (hK : 1 ≤ K) :
    (((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)).card : ℝ) ≤
      (N : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [le_div_iff₀ hKpos]
  have hnat : ((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)).card * K ≤
      ∑ n ∈ Finset.Ioc 0 N, (n.primeFactorsList.length - n.primeFactors.card) := by
    calc ((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)).card * K
        = ∑ _n ∈ (Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card), K := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card),
            (n.primeFactorsList.length - n.primeFactors.card) := by
          refine Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Ioc 0 N, (n.primeFactorsList.length - n.primeFactors.card) := by
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hreal : (((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)).card : ℝ) * (K : ℝ) ≤
      ((∑ n ∈ Finset.Ioc 0 N, (n.primeFactorsList.length - n.primeFactors.card) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact le_trans hreal (first_moment_omega_diff N)

/-- Lemma 2: Turán variance bound for `ω(n) < K`. -/
private lemma turan_bound (N K : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hS : (K : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    (((Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K)).card : ℝ) *
      ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - (K : ℝ)) ^ 2 ≤
      (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (P.card : ℝ) := by
  set S : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  set ωP : ℕ → ℝ := fun n => ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun p _ => by positivity
  -- First moment lower bound
  have hM1 : (N : ℝ) * S - (P.card : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 N, ωP n := by
    have hswap : ∑ n ∈ Finset.Ioc 0 N, ωP n = ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
      simp only [ωP]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_boole, card_Ioc_filter_dvd N p (hP p hp).pos]
    rw [hswap]
    have hterm : ∀ p ∈ P, (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      intro p hp
      have hp_pos : 0 < p := (hP p hp).pos
      have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
      have hdiv : N < p * (N / p + 1) := by
        have := Nat.div_add_mod N p
        have := Nat.mod_lt N hp_pos
        linarith
      have hdivR : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
      have : (N : ℝ) / (p : ℝ) < ((N / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hp_posR).mpr (by linarith)
      linarith
    calc (N : ℝ) * S - (P.card : ℝ)
        = ∑ p ∈ P, ((N : ℝ) / (p : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ P, ((N / p : ℕ) : ℝ) := Finset.sum_le_sum hterm
  -- Second moment upper bound
  have hM2 : ∑ n ∈ Finset.Ioc 0 N, (ωP n) ^ 2 ≤ (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
    have hsq : ∀ n, (ωP n) ^ 2 = ∑ p ∈ P, ∑ q ∈ P, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
      intro n
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap2 : ∑ p ∈ P, ∑ n ∈ Finset.Ioc 0 N, ∑ q ∈ P, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
        ∑ p ∈ P, ∑ q ∈ P, (((Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_boole]
    rw [hswap2]
    have hbound : ∀ p ∈ P, ∀ q ∈ P,
        (((Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) ≤
          (if p = q then (N : ℝ) / (p : ℝ) else 0) + (N : ℝ) / ((p : ℝ) * (q : ℝ)) := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq
        simp only [and_self, ↓reduceIte]
        rw [card_Ioc_filter_dvd N p (hP p hp).pos]
        have h1 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
        have h2 : (0 : ℝ) ≤ (N : ℝ) / ((p : ℝ) * (p : ℝ)) := by positivity
        linarith
      · simp only [hpq, ↓reduceIte, zero_add]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
        have hfilt : (Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n) =
            (Finset.Ioc 0 N).filter (fun n => p * q ∣ n) := by
          ext n
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          exact ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
            fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
        rw [hfilt, card_Ioc_filter_dvd N (p * q) (Nat.mul_pos (hP p hp).pos (hP q hq).pos)]
        have h1 : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
        simpa [Nat.cast_mul] using h1
    calc ∑ p ∈ P, ∑ q ∈ P, (((Finset.Ioc 0 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ)
        ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (N : ℝ) / (p : ℝ) else 0) + (N : ℝ) / ((p : ℝ) * (q : ℝ))) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hbound p hp q hq
      _ = (∑ p ∈ P, ∑ q ∈ P, if p = q then (N : ℝ) / (p : ℝ) else 0) +
            (∑ p ∈ P, ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * (q : ℝ))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (N : ℝ) * S + (N : ℝ) * S ^ 2 := by
          congr 1
          · calc ∑ p ∈ P, ∑ q ∈ P, (if p = q then (N : ℝ) / (p : ℝ) else 0)
                = ∑ p ∈ P, (N : ℝ) / (p : ℝ) := by
                  refine Finset.sum_congr rfl fun p hp => by simp [hp]
              _ = (N : ℝ) * S := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          · calc ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) / ((p : ℝ) * (q : ℝ))
                = ∑ p ∈ P, ((N : ℝ) / (p : ℝ)) * S := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun q _ => by rw [div_mul_div_comm, mul_one]
              _ = (∑ p ∈ P, (N : ℝ) / (p : ℝ)) * S := (Finset.sum_mul ..).symm
              _ = ((N : ℝ) * S) * S := by
                  congr 1
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun p _ => by ring
              _ = (N : ℝ) * S ^ 2 := by ring
  -- Variance upper bound
  have hvar : ∑ n ∈ Finset.Ioc 0 N, (ωP n - S) ^ 2 ≤ (N : ℝ) * S + 2 * S * (P.card : ℝ) := by
    have hexp : ∑ n ∈ Finset.Ioc 0 N, (ωP n - S) ^ 2 =
        (∑ n ∈ Finset.Ioc 0 N, (ωP n) ^ 2) - 2 * S * (∑ n ∈ Finset.Ioc 0 N, ωP n) + (N : ℝ) * S ^ 2 := by
      have hcard : ((Finset.Ioc 0 N).card : ℝ) = (N : ℝ) := by
        rw [Nat.card_Ioc, Nat.sub_zero]
      calc ∑ n ∈ Finset.Ioc 0 N, (ωP n - S) ^ 2
          = ∑ n ∈ Finset.Ioc 0 N, ((ωP n) ^ 2 - 2 * S * ωP n + S ^ 2) := by
            refine Finset.sum_congr rfl fun n _ => by ring
        _ = (∑ n ∈ Finset.Ioc 0 N, (ωP n) ^ 2) - (∑ n ∈ Finset.Ioc 0 N, 2 * S * ωP n) +
              (∑ _n ∈ Finset.Ioc 0 N, S ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ n ∈ Finset.Ioc 0 N, (ωP n) ^ 2) - 2 * S * (∑ n ∈ Finset.Ioc 0 N, ωP n) +
              (N : ℝ) * S ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hexp]
    have h2S : 2 * S * ((N : ℝ) * S - (P.card : ℝ)) ≤ 2 * S * (∑ n ∈ Finset.Ioc 0 N, ωP n) := by
      gcongr
    linarith
  -- Chebyshev step
  have hω_le : ∀ n ∈ Finset.Ioc 0 N, ωP n ≤ (n.primeFactors.card : ℝ) := by
    intro n hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1
    have hboole : ωP n = ((P.filter (fun p => p ∣ n)).card : ℝ) := by
      simp only [ωP, Finset.sum_boole]
    rw [hboole]
    exact_mod_cast Finset.card_le_card (fun p hp => by
      simp only [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hP p hp.1, hp.2, hn0⟩)
  calc (((Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K)).card : ℝ) * (S - (K : ℝ)) ^ 2
      = ∑ _n ∈ (Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K), (S - (K : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K), (ωP n - S) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [Finset.mem_filter] at hn
        have hle1 : ωP n ≤ (n.primeFactors.card : ℝ) := hω_le n hn.1
        have hle2 : (n.primeFactors.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hn.2
        have hpos : 0 ≤ S - (K : ℝ) := by linarith
        have hdiff : S - (K : ℝ) ≤ S - ωP n := by linarith
        have hsq' : (S - (K : ℝ)) ^ 2 ≤ (S - ωP n) ^ 2 := by nlinarith
        linarith
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, (ωP n - S) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro n _ _; positivity
    _ ≤ (N : ℝ) * S + 2 * S * (P.card : ℝ) := hvar

private lemma exists_prime_finset_sum_inv_gt (M : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ M < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
  by_contra h
  push Not at h
  have hsum : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ)) := by
    apply summable_of_sum_le (c := M)
    · intro p; positivity
    · intro s
      have h1 := h (s.image (fun x : Nat.Primes => (x : ℕ))) (by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, _, rfl⟩
        exact q.prop)
      have hsum_eq : ∑ p ∈ s.image (fun x : Nat.Primes => (x : ℕ)), (1 : ℝ) / (p : ℝ) =
          ∑ x ∈ s, (1 : ℝ) / ((x : ℕ) : ℝ) :=
        Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
      linarith
  exact Nat.Primes.not_summable_one_div hsum

private lemma qualifies_imp_cases {n K : ℕ} (hq : qualifies n) :
    K ≤ n.primeFactorsList.length - n.primeFactors.card ∨ n.primeFactors.card < K := by
  rcases hq with ⟨⟨q, hmul⟩, hlt⟩
  have hq2 : 2 ≤ q := by
    by_contra h
    have : q ≤ 1 := by omega
    interval_cases q <;> omega
  have h2le : 2 * n.primeFactors.card ≤ n.primeFactorsList.length := by
    rw [hmul]; nlinarith
  omega

/-- Lemma 3: Asymptotic density of `qualifies` is 0. -/
private lemma tendsto_count_div_zero :
    Tendsto (fun N : ℕ => (count N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < 2 / ε := by positivity
    have : (0 : ℝ) < (K : ℝ) := lt_trans this hK
    have : 0 < K := by exact_mod_cast this
    omega
  have hK_inv : 1 / (K : ℝ) < ε / 2 := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
    have h1 := (div_lt_iff₀ hε).mp hK
    linarith
  obtain ⟨P, hP, hS⟩ := exists_prime_finset_sum_inv_gt (max (2 * (K : ℝ)) (16 / ε))
  set S : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hS_2K : 2 * (K : ℝ) < S := lt_of_le_of_lt (le_max_left _ _) hS
  have hS_16 : 16 / ε < S := lt_of_le_of_lt (le_max_right _ _) hS
  have hS_pos : 0 < S := by
    have : (0 : ℝ) < 16 / ε := by positivity
    linarith
  have hSK_pos : 0 < S - (K : ℝ) := by linarith
  refine ⟨max 1 (2 * P.card), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2P : 2 * P.card ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hcard_le : count N ≤
      ((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)).card +
      ((Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K)).card := by
    unfold count
    calc ((Finset.Ioc 0 N).filter qualifies).card
        ≤ (((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)) ∪
            ((Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K))).card := by
          refine Finset.card_le_card fun n hn => ?_
          simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
          rcases qualifies_imp_cases (K := K) hn.2 with h1 | h2
          · exact Or.inl ⟨hn.1, h1⟩
          · exact Or.inr ⟨hn.1, h2⟩
      _ ≤ _ := Finset.card_union_le _ _
  have h1 := card_large_omega_diff_le N K hK1
  have h2 := turan_bound N K P hP (by linarith)
  have h2' : (((Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K)).card : ℝ) / (N : ℝ) ≤
      (2 * S) / (S - (K : ℝ)) ^ 2 := by
    have hP_le : 2 * (P.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2P
    have hnum : (N : ℝ) * S + 2 * S * (P.card : ℝ) ≤ 2 * (N : ℝ) * S := by nlinarith
    have hle : (((Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K)).card : ℝ) * (S - (K : ℝ)) ^ 2 ≤
        2 * (N : ℝ) * S := le_trans h2 hnum
    have hsq_pos : 0 < (S - (K : ℝ)) ^ 2 := by positivity
    rw [div_le_div_iff₀ hNpos hsq_pos]
    linarith
  have h2'' : (2 * S) / (S - (K : ℝ)) ^ 2 < ε / 2 := by
    have hSK_half : S / 2 < S - (K : ℝ) := by linarith
    have hsq_lt : (S / 2) ^ 2 < (S - (K : ℝ)) ^ 2 := by nlinarith
    have hsq_pos : 0 < (S - (K : ℝ)) ^ 2 := by positivity
    have h1' : (2 * S) / (S - (K : ℝ)) ^ 2 ≤ (2 * S) / (S / 2) ^ 2 := by
      gcongr
    have h2' : (2 * S) / (S / 2) ^ 2 = 8 / S := by
      field_simp [ne_of_gt hS_pos]
      ring
    have h3' : 8 / S < ε / 2 := by
      rw [div_lt_div_iff₀ hS_pos (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hε).mp hS_16
      linarith
    linarith
  have h1' : (((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)).card : ℝ) / (N : ℝ) ≤
      1 / (K : ℝ) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    rw [div_le_div_iff₀ hNpos hKpos]
    have := (le_div_iff₀ hKpos).mp h1
    linarith
  have hcast : (count N : ℝ) / (N : ℝ) ≤
      (((Finset.Ioc 0 N).filter (fun n => K ≤ n.primeFactorsList.length - n.primeFactors.card)).card : ℝ) / (N : ℝ) +
      (((Finset.Ioc 0 N).filter (fun n => n.primeFactors.card < K)).card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    gcongr
    exact_mod_cast hcard_le
  linarith

private lemma length_primeFactorsList_two_pow (m : ℕ) : (2 ^ m).primeFactorsList.length = m := by
  have h2 : (2 : ℕ).primeFactorsList.length = 1 := by
    have hprod : (2 : ℕ).primeFactorsList.prod = 2 := Nat.prod_primeFactorsList (by norm_num)
    have hmem : ∀ q ∈ (2 : ℕ).primeFactorsList, 2 ≤ q := fun q hq =>
      (Nat.prime_of_mem_primeFactorsList hq).two_le
    match hl : (2 : ℕ).primeFactorsList with
    | [] => simp [hl] at hprod
    | [_a] => simp
    | a :: b :: t =>
      rw [hl] at hprod hmem
      have ha : 2 ≤ a := hmem a (by simp)
      have hb : 2 ≤ b := hmem b (by simp)
      have ht : 1 ≤ t.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero fun h0 => by
        have := hmem 0 (by simp [h0]); omega)
      simp only [List.prod_cons] at hprod
      have hbt : 2 ≤ b * t.prod := by nlinarith
      nlinarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hperm : (2 ^ m * 2).primeFactorsList.Perm ((2 ^ m).primeFactorsList ++ (2 : ℕ).primeFactorsList) :=
      Nat.perm_primeFactorsList_mul (by positivity) (by norm_num)
    rw [hperm.length_eq, List.length_append, ih, h2]

private lemma qualifies_infinite : {n : ℕ | qualifies n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => 2 ^ (k + 2)) ?_ ?_
  · intro a b h
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
    omega
  · intro k
    change qualifies (2 ^ (k + 2))
    unfold qualifies
    have hpf : (2 ^ (k + 2)).primeFactors = {2} := by
      rw [Nat.primeFactors_pow _ (by omega), Nat.Prime.primeFactors Nat.prime_two]
    rw [hpf, Finset.card_singleton, length_primeFactorsList_two_pow]
    exact ⟨one_dvd _, by omega⟩

private lemma not_qualifies_zero : ¬ qualifies 0 := by
  unfold qualifies
  simp

private lemma count_nth_qualifies (N : ℕ) : count (Nat.nth qualifies N) = N + 1 := by
  unfold count
  have hmono : StrictMono (Nat.nth qualifies) := Nat.nth_strictMono qualifies_infinite
  have heq : (Finset.Ioc 0 (Nat.nth qualifies N)).filter qualifies =
      (Finset.range (N + 1)).image (Nat.nth qualifies) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hxle⟩, hxq⟩
      refine ⟨Nat.count qualifies x, ?_, Nat.nth_count hxq⟩
      have hle : Nat.nth qualifies (Nat.count qualifies x) ≤ Nat.nth qualifies N := by
        rwa [Nat.nth_count hxq]
      have : Nat.count qualifies x ≤ N := hmono.le_iff_le.mp hle
      omega
    · rintro ⟨k, hk, rfl⟩
      have hkq : qualifies (Nat.nth qualifies k) := Nat.nth_mem_of_infinite qualifies_infinite k
      have hpos : 0 < Nat.nth qualifies k := by
        by_contra h
        have h0 : Nat.nth qualifies k = 0 := by omega
        exact not_qualifies_zero (h0 ▸ hkq)
      exact ⟨⟨hpos, hmono.monotone (by omega)⟩, hkq⟩
  rw [heq, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]

end OMA.S_oeis_a245080.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245080.main) := by
  rintro ⟨c, hc_pos, _, htend⟩
  have hmono : StrictMono (Nat.nth OMA.S_oeis_a245080.qualifies) :=
    Nat.nth_strictMono OMA.S_oeis_a245080.Disproof.qualifies_infinite
  have htend_nth : Filter.Tendsto (Nat.nth OMA.S_oeis_a245080.qualifies) Filter.atTop Filter.atTop :=
    hmono.tendsto_atTop
  have htend_zero : Filter.Tendsto
      (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (Nat.nth OMA.S_oeis_a245080.qualifies N))
      Filter.atTop (nhds 0) := by
    have hcomp := OMA.S_oeis_a245080.Disproof.tendsto_count_div_zero.comp htend_nth
    refine hcomp.congr fun N => ?_
    simp [Function.comp, OMA.S_oeis_a245080.Disproof.count_nth_qualifies]
  have hc0 : c = 0 := tendsto_nhds_unique htend htend_zero
  linarith
