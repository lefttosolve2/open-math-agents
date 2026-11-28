import OMAStatements.S_oeis_a265714

namespace OMA.S_oeis_a265714_Proof

open OMA.S_oeis_a265714

private def sigma' (d : ℕ) : ℕ := ∑ e ∈ d.divisors, e

private lemma sigma'_pos {d : ℕ} (hd : 0 < d) : 0 < sigma' d := by
  unfold sigma'
  have h1 : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne'⟩
  have hle : 1 ≤ ∑ e ∈ d.divisors, e :=
    Finset.single_le_sum (f := fun e => e) (fun _ _ => Nat.zero_le _) h1
  omega

private lemma sum_divisors_mul {R : Type*} [CommSemiring R] (f : ℕ → R)
    (hf : ∀ x y, Nat.Coprime x y → f (x * y) = f x * f y)
    {a b : ℕ} (hab : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, f d = (∑ x ∈ a.divisors, f x) * (∑ y ∈ b.divisors, f y) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?hi ?inj ?surj ?heq
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Nat.mem_divisors.mp h1 with ⟨hd1, ha0⟩
    rcases Nat.mem_divisors.mp h2 with ⟨hd2, hb0⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hd1 hd2, mul_ne_zero ha0 hb0⟩
  · intro p1 hp1 p2 hp2 hmul
    rcases Finset.mem_product.mp hp1 with ⟨h11, h12⟩
    rcases Finset.mem_product.mp hp2 with ⟨h21, h22⟩
    rcases Nat.mem_divisors.mp h11 with ⟨hd11, ha0⟩
    rcases Nat.mem_divisors.mp h12 with ⟨hd12, _⟩
    rcases Nat.mem_divisors.mp h21 with ⟨hd21, _⟩
    rcases Nat.mem_divisors.mp h22 with ⟨hd22, _⟩
    have hc1 : Nat.Coprime p1.1 p2.2 := hab.coprime_dvd_left hd11 |>.coprime_dvd_right hd22
    have hc2 : Nat.Coprime p2.1 p1.2 := hab.coprime_dvd_left hd21 |>.coprime_dvd_right hd12
    have hdvd1 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right p1.1 p1.2)
    have hdvd2 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right p2.1 p2.2)
    have heq1 : p1.1 = p2.1 := Nat.dvd_antisymm hdvd1 hdvd2
    have hp1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hd11 (Nat.pos_of_ne_zero ha0)
    have heq2 : p1.2 = p2.2 := mul_left_cancel₀ hp1_pos.ne' (heq1 ▸ hmul)
    exact Prod.ext heq1 heq2
  · intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdd, hab0⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
    · have hgcd : Nat.gcd d (a * b) = Nat.gcd d a * Nat.gcd d b := hab.gcd_mul d
      rw [← hgcd, Nat.gcd_eq_left hdd]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rcases Nat.mem_divisors.mp h1 with ⟨hd1, _⟩
    rcases Nat.mem_divisors.mp h2 with ⟨hd2, _⟩
    exact (hf p.1 p.2 (hab.coprime_dvd_left hd1 |>.coprime_dvd_right hd2)).symm

private lemma sigma'_mul {a b : ℕ} (hab : Nat.Coprime a b) :
    sigma' (a * b) = sigma' a * sigma' b :=
  sum_divisors_mul id (fun _ _ _ => rfl) hab

private lemma g_eq_sum_sigma' (k : ℕ) :
    g k = ∑ d ∈ k.divisors, (1 : ℚ) / (sigma' d : ℚ) := rfl

private lemma g_mul {a b : ℕ} (hab : Nat.Coprime a b) :
    g (a * b) = g a * g b := by
  simp only [g_eq_sum_sigma']
  refine sum_divisors_mul (fun d => (1 : ℚ) / (sigma' d : ℚ)) ?_ hab
  intro x y hxy
  rw [sigma'_mul hxy, Nat.cast_mul, one_div_mul_one_div]

private lemma g_nonneg (k : ℕ) : 0 ≤ g k := by
  rw [g_eq_sum_sigma']
  exact Finset.sum_nonneg (fun d _ => by positivity)

private lemma g_one : g 1 = 1 := by
  simp [g]

private lemma one_le_g {k : ℕ} (hk : 0 < k) : (1 : ℚ) ≤ g k := by
  rw [g_eq_sum_sigma']
  have h1 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩
  have hle : (1 : ℚ) / (sigma' 1 : ℚ) ≤ ∑ d ∈ k.divisors, (1 : ℚ) / (sigma' d : ℚ) :=
    Finset.single_le_sum (f := fun d => (1 : ℚ) / (sigma' d : ℚ)) (fun d _ => by positivity) h1
  have hs1 : sigma' 1 = 1 := by simp [sigma']
  rw [hs1] at hle
  simpa using hle

private lemma g_prime_pow_succ {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    g (p ^ (a + 1)) = g (p ^ a) + (1 : ℚ) / (sigma' (p ^ (a + 1)) : ℚ) := by
  simp only [g_eq_sum_sigma', Nat.divisors_prime_pow hp, Finset.sum_map]
  exact Finset.sum_range_succ (fun i => (1 : ℚ) / (sigma' (p ^ i) : ℚ)) (a + 1)

private lemma g_prime_pow_le {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    g (p ^ a) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  simp only [g_eq_sum_sigma', Nat.divisors_prime_pow hp, Finset.sum_map]
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp_sub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hterm : ∀ i ∈ Finset.range (a + 1),
      (1 : ℚ) / (sigma' (p ^ i) : ℚ) ≤ (1 / (p : ℚ)) ^ i := by
    intro i _
    have hpi_pos : 0 < p ^ i := pow_pos hp.pos i
    have hmem : p ^ i ∈ (p ^ i).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hpi_pos.ne'⟩
    have hle : p ^ i ≤ sigma' (p ^ i) :=
      Finset.single_le_sum (f := fun e => e) (fun _ _ => Nat.zero_le _) hmem
    have hle_q : ((p : ℚ) ^ i) ≤ (sigma' (p ^ i) : ℚ) := by exact_mod_cast hle
    have hpi_q_pos : (0 : ℚ) < (p : ℚ) ^ i := pow_pos hp_pos i
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hpi_q_pos hle_q
  calc
    ∑ i ∈ Finset.range (a + 1), (1 : ℚ) / (sigma' (p ^ i) : ℚ)
      ≤ ∑ i ∈ Finset.range (a + 1), (1 / (p : ℚ)) ^ i := Finset.sum_le_sum hterm
    _ = ((1 / (p : ℚ)) ^ (a + 1) - 1) / (1 / (p : ℚ) - 1) := by
        refine geom_sum_eq ?_ (a + 1)
        have : (1 : ℚ) / (p : ℚ) < 1 := by
          rw [div_lt_one hp_pos]
          linarith
        linarith
    _ ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        have hpow : (0 : ℚ) ≤ (1 / (p : ℚ)) ^ (a + 1) := by positivity
        have hden : 1 / (p : ℚ) - 1 = -(((p : ℚ) - 1) / (p : ℚ)) := by
          field_simp
          ring
        rw [hden, div_neg, neg_le_iff_add_nonneg]
        have h2 : (1 - (1 / (p : ℚ)) ^ (a + 1)) / (((p : ℚ) - 1) / (p : ℚ)) ≤
            1 / (((p : ℚ) - 1) / (p : ℚ)) := by
          apply div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h3 : 1 / (((p : ℚ) - 1) / (p : ℚ)) = (p : ℚ) / ((p : ℚ) - 1) := by
          field_simp
        have h4 : ((1 / (p : ℚ)) ^ (a + 1) - 1) / (((p : ℚ) - 1) / (p : ℚ)) =
            -((1 - (1 / (p : ℚ)) ^ (a + 1)) / (((p : ℚ) - 1) / (p : ℚ))) := by
          ring
        linarith

private lemma g_le_prod_primeFactors :
    ∀ k : ℕ, 0 < k → g k ≤ ∏ p ∈ k.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      simp [g_one]
    · have hp : Nat.Prime k.minFac := Nat.minFac_prime hk1
      set p := k.minFac
      set a := k.factorization p
      have hp_dvd : p ∣ k := Nat.minFac_dvd k
      have ha_pos : 0 < a := hp.factorization_pos_of_dvd hk.ne' hp_dvd
      have hpa_dvd : p ^ a ∣ k := Nat.ordProj_dvd k p
      set r := k / p ^ a
      have hk_eq : r * p ^ a = k := Nat.div_mul_cancel hpa_dvd
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
        rw [hr0, zero_mul] at hk_eq
        omega
      have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
      have hr_lt : r < k := by
        calc r = r * 1 := (mul_one r).symm
          _ < r * p ^ a := Nat.mul_lt_mul_of_pos_left hpa_gt1 hr_pos
          _ = k := hk_eq
      have hcop : Nat.Coprime r (p ^ a) :=
        (Nat.coprime_ordCompl hp hk.ne').symm.pow_right a
      have hp_mem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hk.ne'⟩
      have hpf_eq : r.primeFactors = k.primeFactors.erase p := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_erase]
        constructor
        · rintro ⟨hq, hqr, _⟩
          have hqp : q ≠ p := by
            intro heq
            subst heq
            have h1 : p ∣ Nat.gcd r (p ^ a) := Nat.dvd_gcd hqr (dvd_pow_self p ha_pos.ne')
            rw [hcop.gcd_eq_one] at h1
            exact hp.not_dvd_one h1
          exact ⟨hqp, hq, dvd_trans hqr (hk_eq ▸ dvd_mul_right r (p ^ a)), hk.ne'⟩
        · rintro ⟨hqp, hq, hqk, _⟩
          have hq_cop : Nat.Coprime q (p ^ a) :=
            ((Nat.coprime_primes hq hp).mpr hqp).pow_right a
          have hqr : q ∣ r := hq_cop.dvd_of_dvd_mul_right (hk_eq.symm ▸ hqk)
          exact ⟨hq, hqr, hr_pos.ne'⟩
      rw [← hk_eq, g_mul hcop]
      have h1 : g r ≤ ∏ q ∈ r.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) := ih r hr_lt hr_pos
      have h2 : g (p ^ a) ≤ (p : ℚ) / ((p : ℚ) - 1) := g_prime_pow_le hp a
      have h3 : g r * g (p ^ a) ≤
          (∏ q ∈ r.primeFactors, ((q : ℚ) / ((q : ℚ) - 1))) * ((p : ℚ) / ((p : ℚ) - 1)) :=
        mul_le_mul h1 h2 (g_nonneg _) (le_trans (g_nonneg _) h1)
      rw [hpf_eq] at h3
      calc
        g r * g (p ^ a)
          ≤ (∏ q ∈ k.primeFactors.erase p, ((q : ℚ) / ((q : ℚ) - 1))) * ((p : ℚ) / ((p : ℚ) - 1)) := h3
        _ = ((p : ℚ) / ((p : ℚ) - 1)) * ∏ q ∈ k.primeFactors.erase p, ((q : ℚ) / ((q : ℚ) - 1)) :=
            mul_comm _ _
        _ = ∏ q ∈ k.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) :=
            Finset.mul_prod_erase k.primeFactors (fun q : ℕ => (q : ℚ) / ((q : ℚ) - 1)) hp_mem
        _ = ∏ q ∈ (r * p ^ a).primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) := by rw [hk_eq]

private lemma prod_Icc_telescope (m : ℕ) :
    ∏ j ∈ Finset.Icc 2 m, ((j : ℚ) / ((j : ℚ) - 1)) = if m ≤ 1 then 1 else (m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m ≤ 1
    · interval_cases m
      · simp
      · simp
        norm_num
    · have hm2 : 2 ≤ m := by omega
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
      rw [hIcc, Finset.prod_insert hnotmem, ih, if_neg hm, if_neg (by omega : ¬ m + 1 ≤ 1)]
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast
      rw [add_sub_cancel_right]
      exact div_mul_cancel₀ _ hm_ne

private lemma exists_large_prime_factor {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hg : (n : ℚ) ≤ g k) :
    ∃ p ∈ k.primeFactors, n ≤ p + 1 := by
  by_contra h
  push Not at h
  have hsub : k.primeFactors ⊆ Finset.Icc 2 (n - 2) := by
    intro p hp
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp_lt : p + 1 < n := h p hp
    exact Finset.mem_Icc.mpr ⟨hp_prime.two_le, by omega⟩
  have h1 : g k ≤ ∏ p ∈ k.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := g_le_prod_primeFactors k hk
  have h2 : ∏ p ∈ k.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ j ∈ Finset.Icc 2 (n - 2), ((j : ℚ) / ((j : ℚ) - 1)) := by
    rw [← Finset.prod_sdiff hsub]
    refine le_mul_of_one_le_left ?_ ?_
    · refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    · refine Finset.one_le_prod fun j hj => ?_
      have hj2 : (2 : ℚ) ≤ (j : ℚ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1
      rw [one_le_div (by linarith : (0 : ℚ) < (j : ℚ) - 1)]
      linarith
  rw [prod_Icc_telescope] at h2
  have h3 : (if n - 2 ≤ 1 then (1 : ℚ) else ((n - 2 : ℕ) : ℚ)) < (n : ℚ) := by
    split_ifs with hle
    · have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    · have : n - 2 < n := by omega
      exact_mod_cast this
  linarith

private lemma least_ge_imp_lt_succ {n k : ℕ} (hn : 1 ≤ n)
    (hk : IsLeast {m : ℕ | 0 < m ∧ (n : ℚ) ≤ g m} k) :
    g k < (n : ℚ) + 1 := by
  rcases hk with ⟨⟨hk_pos, hk_ge⟩, hk_lb⟩
  by_cases hn1 : n = 1
  · subst hn1
    have h1_mem : 1 ∈ {m : ℕ | 0 < m ∧ ((1 : ℕ) : ℚ) ≤ g m} := by
      simp [g_one]
    have hk_le1 : k ≤ 1 := hk_lb h1_mem
    have hk1 : k = 1 := by omega
    subst hk1
    simp [g_one]
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨p, hp_mem, hp_ge⟩ := exists_large_prime_factor hn2 hk_pos hk_ge
    have hp : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd : p ∣ k := (Nat.mem_primeFactors.mp hp_mem).2.1
    set a := k.factorization p
    have ha_pos : 0 < a := hp.factorization_pos_of_dvd hk_pos.ne' hp_dvd
    have hpa_dvd : p ^ a ∣ k := Nat.ordProj_dvd k p
    set m := k / p ^ a
    have hk_eq : m * p ^ a = k := Nat.div_mul_cancel hpa_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
      rw [hm0, zero_mul] at hk_eq
      omega
    have hcop_a : Nat.Coprime m (p ^ a) :=
      (Nat.coprime_ordCompl hp hk_pos.ne').symm.pow_right a
    have hcop_a1 : Nat.Coprime m (p ^ (a - 1)) :=
      (Nat.coprime_ordCompl hp hk_pos.ne').symm.pow_right (a - 1)
    set k' := m * p ^ (a - 1)
    have hk'_pos : 0 < k' := mul_pos hm_pos (pow_pos hp.pos _)
    have hk'_lt : k' < k := by
      rw [← hk_eq]
      have hpow_lt : p ^ (a - 1) < p ^ a :=
        Nat.pow_lt_pow_right hp.one_lt (by omega)
      exact Nat.mul_lt_mul_of_pos_left hpow_lt hm_pos
    have hk'_lt_n : g k' < (n : ℚ) := by
      by_contra hge
      push Not at hge
      have hmem : k' ∈ {m : ℕ | 0 < m ∧ (n : ℚ) ≤ g m} := ⟨hk'_pos, hge⟩
      have := hk_lb hmem
      omega
    have ha_eq : a - 1 + 1 = a := by omega
    have hgk : g k = g k' + g m / (sigma' (p ^ a) : ℚ) := by
      rw [← hk_eq, g_mul hcop_a, ← ha_eq, g_prime_pow_succ hp (a - 1), ha_eq,
          mul_add, ← g_mul hcop_a1]
      ring
    have hgm_le : g m ≤ g k' := by
      rw [show k' = m * p ^ (a - 1) from rfl, g_mul hcop_a1]
      have h1 : (1 : ℚ) ≤ g (p ^ (a - 1)) := one_le_g (pow_pos hp.pos _)
      exact le_mul_of_one_le_right (g_nonneg m) h1
    have hsigma_ge : p + 1 ≤ sigma' (p ^ a) := by
      unfold sigma'
      have hpa_ne : p ^ a ≠ 0 := (pow_pos hp.pos a).ne'
      have h1_mem : 1 ∈ (p ^ a).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hpa_ne⟩
      have hp_mem' : p ∈ (p ^ a).divisors :=
        Nat.mem_divisors.mpr ⟨dvd_pow_self p ha_pos.ne', hpa_ne⟩
      have hpair : ({1, p} : Finset ℕ) ⊆ (p ^ a).divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h1_mem
        · exact hp_mem'
      have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
      have hsum : ∑ e ∈ ({1, p} : Finset ℕ), e ≤ ∑ e ∈ (p ^ a).divisors, e :=
        Finset.sum_le_sum_of_subset hpair
      rw [Finset.sum_pair hne] at hsum
      omega
    have hsigma_ge_n : (n : ℚ) ≤ (sigma' (p ^ a) : ℚ) := by
      exact_mod_cast le_trans hp_ge hsigma_ge
    have hn_pos_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have hsigma_pos_q : (0 : ℚ) < (sigma' (p ^ a) : ℚ) := lt_of_lt_of_le hn_pos_q hsigma_ge_n
    have hdiv_lt : g m / (sigma' (p ^ a) : ℚ) < 1 := by
      rw [div_lt_one hsigma_pos_q]
      exact lt_of_le_of_lt hgm_le (lt_of_lt_of_le hk'_lt_n hsigma_ge_n)
    linarith

private lemma isLeast_ge_imp_isLeast_floor {n k : ℕ} (hn : 1 ≤ n)
    (hk : IsLeast {m : ℕ | 0 < m ∧ (n : ℚ) ≤ g m} k) :
    IsLeast {m : ℕ | 0 < m ∧ ⌊g m⌋ = (n : ℤ)} k := by
  have hlt : g k < (n : ℚ) + 1 := least_ge_imp_lt_succ hn hk
  refine ⟨⟨hk.1.1, ?_⟩, ?_⟩
  · rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hk.1.2, by exact_mod_cast hlt⟩
  · intro m ⟨hm_pos, hm_fl⟩
    apply hk.2
    refine ⟨hm_pos, ?_⟩
    have hle : ((⌊g m⌋ : ℤ) : ℚ) ≤ g m := Int.floor_le (g m)
    rw [hm_fl] at hle
    exact_mod_cast hle

end OMA.S_oeis_a265714_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a265714.main := by
  intro n hn k
  constructor
  · intro hk
    have hne : {m : ℕ | 0 < m ∧ (n : ℚ) ≤ OMA.S_oeis_a265714.g m}.Nonempty := by
      refine ⟨k, hk.1.1, ?_⟩
      have hle : ((⌊OMA.S_oeis_a265714.g k⌋ : ℤ) : ℚ) ≤ OMA.S_oeis_a265714.g k :=
        Int.floor_le (OMA.S_oeis_a265714.g k)
      rw [hk.1.2] at hle
      exact_mod_cast hle
    have hk0 : IsLeast {m : ℕ | 0 < m ∧ (n : ℚ) ≤ OMA.S_oeis_a265714.g m}
        (sInf {m : ℕ | 0 < m ∧ (n : ℚ) ≤ OMA.S_oeis_a265714.g m}) :=
      ⟨Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩
    have hk0_fl : IsLeast {m : ℕ | 0 < m ∧ ⌊OMA.S_oeis_a265714.g m⌋ = (n : ℤ)}
        (sInf {m : ℕ | 0 < m ∧ (n : ℚ) ≤ OMA.S_oeis_a265714.g m}) :=
      OMA.S_oeis_a265714_Proof.isLeast_ge_imp_isLeast_floor hn hk0
    have heq : k = sInf {m : ℕ | 0 < m ∧ (n : ℚ) ≤ OMA.S_oeis_a265714.g m} :=
      hk.unique hk0_fl
    exact heq ▸ hk0
  · exact OMA.S_oeis_a265714_Proof.isLeast_ge_imp_isLeast_floor hn
