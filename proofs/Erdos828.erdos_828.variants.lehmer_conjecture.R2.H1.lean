import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2

-- Step Erdos828.erdos_828.variants.lehmer_conjecture.R2.H1: hypothesis H1 of reduction Erdos828.erdos_828.variants.lehmer_conjecture.R2
-- Credit: @josephabickel

namespace Erdos828R2H1

open Finset

private lemma ratio_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast (le_trans ha hab)
    linarith
  rw [div_le_div_iff₀ hb1 ha1]
  have hab' : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  nlinarith

private lemma one_le_ratio {a : ℕ} (ha : 2 ≤ a) :
    (1 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
    have : (2 : ℚ) ≤ a := by exact_mod_cast ha
    linarith
  rw [le_div_iff₀ ha1]
  linarith

private lemma prod_ratio_le_of_cutoff (S L : Finset ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hScard : S.card ≤ L.card)
    (hS2 : ∀ p ∈ S, 2 ≤ p)
    (hL2 : ∀ q ∈ L, 2 ≤ q)
    (hLM : ∀ q ∈ L, q ≤ M)
    (hSM : ∀ p ∈ S, p ∉ L → M ≤ p) :
    (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ q ∈ L, (q : ℚ) / ((q : ℚ) - 1) := by
  have hSsplit : ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) =
      (∏ p ∈ S ∩ L, (p : ℚ) / ((p : ℚ) - 1)) * (∏ p ∈ S \ L, (p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2)]
    congr 1; ext x; simp; tauto
  have hLsplit : ∏ q ∈ L, (q : ℚ) / ((q : ℚ) - 1) =
      (∏ q ∈ S ∩ L, (q : ℚ) / ((q : ℚ) - 1)) * (∏ q ∈ L \ S, (q : ℚ) / ((q : ℚ) - 1)) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).1)]
    congr 1; ext x; simp; tauto
  rw [hSsplit, hLsplit]
  have hnonneg_inter : 0 ≤ ∏ p ∈ S ∩ L, (p : ℚ) / ((p : ℚ) - 1) :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (one_le_ratio (hS2 p (Finset.mem_inter.mp hp).1))
  refine mul_le_mul_of_nonneg_left ?_ hnonneg_inter
  have hcard_le : (S \ L).card ≤ (L \ S).card := by
    have h1 : (S ∩ L).card + (S \ L).card = S.card := Finset.card_inter_add_card_sdiff S L
    have h2 : (L ∩ S).card + (L \ S).card = L.card := Finset.card_inter_add_card_sdiff L S
    rw [Finset.inter_comm] at h2
    omega
  have h1 : (∏ p ∈ S \ L, (p : ℚ) / ((p : ℚ) - 1)) ≤ ((M : ℚ) / ((M : ℚ) - 1)) ^ (S \ L).card := by
    calc ∏ p ∈ S \ L, (p : ℚ) / ((p : ℚ) - 1)
        ≤ ∏ _p ∈ S \ L, (M : ℚ) / ((M : ℚ) - 1) := by
          refine Finset.prod_le_prod (fun p hp => le_trans zero_le_one (one_le_ratio (hS2 p (Finset.mem_sdiff.mp hp).1))) ?_
          intro p hp
          exact ratio_anti hM (hSM p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
      _ = ((M : ℚ) / ((M : ℚ) - 1)) ^ (S \ L).card := by rw [Finset.prod_const]
  have h2 : ((M : ℚ) / ((M : ℚ) - 1)) ^ (S \ L).card ≤ ((M : ℚ) / ((M : ℚ) - 1)) ^ (L \ S).card :=
    pow_le_pow_right₀ (one_le_ratio hM) hcard_le
  have h3 : ((M : ℚ) / ((M : ℚ) - 1)) ^ (L \ S).card ≤ ∏ q ∈ L \ S, (q : ℚ) / ((q : ℚ) - 1) := by
    calc ((M : ℚ) / ((M : ℚ) - 1)) ^ (L \ S).card
        = ∏ _q ∈ L \ S, (M : ℚ) / ((M : ℚ) - 1) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ L \ S, (q : ℚ) / ((q : ℚ) - 1) := by
          refine Finset.prod_le_prod (fun _ _ => le_trans zero_le_one (one_le_ratio hM)) ?_
          intro q hq
          exact ratio_anti (hL2 q (Finset.mem_sdiff.mp hq).1) (hLM q (Finset.mem_sdiff.mp hq).1)
  exact le_trans h1 (le_trans h2 h3)

private lemma prime_ge_23_of_not_mem (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (hL : p ∉ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ)) : 23 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have : p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
    interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this hL
  tauto

private lemma prime_ge_31_of_not_mem_1 (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (hL : p ∉ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ)) : 31 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have : p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this hL
  tauto

private lemma prime_ge_31_of_not_mem_2 (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h11 : p ≠ 11)
    (hL : p ∉ ({5, 7, 13, 17, 19, 23, 29} : Finset ℕ)) : 31 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have : p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
    interval_cases p <;> first | decide | (exfalso; norm_num at hp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this hL
  tauto

private lemma prod_mod_three_eq_one (T : Finset ℕ) (f : ℕ → ℕ) (hT : ∀ q ∈ T, f q % 3 = 1) :
    (∏ q ∈ T, f q) % 3 = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hT a (Finset.mem_insert_self a s),
      ih fun q hq => hT q (Finset.mem_insert_of_mem hq)]

theorem main : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2.H1 := by
  intro n hn hnp hcard hdvd
  have hn0 : n ≠ 0 := by omega
  set S := n.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hS_dvd : ∀ p ∈ S, p ∣ n := fun p hp => Nat.dvd_of_mem_primeFactors hp
  have hS2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (hS_prime p hp).two_le
  -- Step 1: n is squarefree, so n.factorization p = 1 for all p ∈ S
  have hfac1 : ∀ p ∈ S, n.factorization p = 1 := by
    intro p hp
    have hp_prime := hS_prime p hp
    have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hn0 (hS_dvd p hp)
    by_contra hne1
    have hge2 : 2 ≤ n.factorization p := by omega
    have hpp : p ^ 2 ∣ n := by
      calc p ^ 2 ∣ p ^ n.factorization p := pow_dvd_pow p hge2
        _ ∣ n := Nat.ordProj_dvd n p
    -- p ∣ (p ^ n.factorization p).totient ∣ n.totient ∣ n - 1
    have hpdvd_tot : p ∣ n.totient := by
      have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
        (Nat.coprime_ordCompl hp_prime hn0).pow_left _
      have hmul : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      conv_rhs => rw [hmul]
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp_prime hpos]
      have h1 : p ∣ p ^ (n.factorization p - 1) := dvd_pow_self p (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
    have hpdvd_sub : p ∣ n - 1 := dvd_trans hpdvd_tot hdvd
    have hpdvd_1 : p ∣ 1 := by
      have hsub : n - (n - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (hS_dvd p hp) hpdvd_sub
    exact hp_prime.not_dvd_one hpdvd_1
  -- Step 2: n = ∏ p ∈ S, p and n.totient = ∏ p ∈ S, (p - 1)
  have hn_prod : n = ∏ p ∈ S, p := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    calc n = ∏ p ∈ S, p ^ n.factorization p := h.symm
      _ = ∏ p ∈ S, p := Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp, pow_one]
  have htot_prod : n.totient = ∏ p ∈ S, (p - 1) := by
    have h := Nat.totient_eq_prod_factorization hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    calc n.totient = ∏ p ∈ S, p ^ (n.factorization p - 1) * (p - 1) := h
      _ = ∏ p ∈ S, (p - 1) := Finset.prod_congr rfl fun p hp => by rw [hfac1 p hp]; simp
  -- Step 3: S.card ≥ 2 (since n > 1 is not prime)
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt2
    have hle1 : S.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hn_prod; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hpS : p ∈ S := by rw [hp]; simp
      rw [hp, Finset.prod_singleton] at hn_prod
      exact hnp (hn_prod ▸ hS_prime p hpS)
  -- Step 4: No p, q ∈ S with p ∣ q - 1
  have hno_div : ∀ p ∈ S, ∀ q ∈ S, ¬ (p ∣ q - 1) := by
    intro p hp q hq hdiv
    have hpdvd_tot : p ∣ n.totient := by
      rw [htot_prod]
      exact dvd_trans hdiv (Finset.dvd_prod_of_mem (fun r => r - 1) hq)
    have hpdvd_sub : p ∣ n - 1 := dvd_trans hpdvd_tot hdvd
    have hpdvd_1 : p ∣ 1 := by
      have hsub : n - (n - 1) = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (hS_dvd p hp) hpdvd_sub
    exact (hS_prime p hp).not_dvd_one hpdvd_1
  -- Step 5: 2 ∉ S
  have h2_not : 2 ∉ S := by
    intro h2
    have hne : (S.erase 2).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem h2]; omega
    obtain ⟨q, hq⟩ := hne
    have hqS : q ∈ S := Finset.mem_of_mem_erase hq
    have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq
    have hq_odd : Odd q := (hS_prime q hqS).odd_of_ne_two hq2
    obtain ⟨m, hm⟩ := hq_odd
    exact hno_div 2 h2 q hqS ⟨m, by omega⟩
  -- Step 6: n - 1 = k * n.totient with 2 ≤ k and (k : ℚ) < ∏ p ∈ S, p / (p - 1)
  obtain ⟨k, hk⟩ := hdvd
  have htot_lt : n.totient < n - 1 := by
    have hle := Nat.totient_le n
    have hne_sub : n.totient ≠ n - 1 := fun h => hnp ((Nat.totient_eq_iff_prime (by omega)).mp h)
    have hlt_n : n.totient < n := Nat.totient_lt n hn
    omega
  have hk_ge2 : 2 ≤ k := by
    have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
    rcases k with _ | _ | k'
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have hratio_gt : (k : ℚ) < ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) := by
    have hprod_pos : (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) - 1) :=
      Finset.prod_pos fun p hp => by
        have : (2 : ℚ) ≤ p := by exact_mod_cast hS2 p hp
        linarith
    have hprod_div : ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) =
        (∏ p ∈ S, (p : ℚ)) / (∏ p ∈ S, ((p : ℚ) - 1)) :=
      Finset.prod_div_distrib (fun p : ℕ => (p : ℚ)) (fun p : ℕ => (p : ℚ) - 1)
    rw [hprod_div, lt_div_iff₀ hprod_pos]
    have hn_cast : (∏ p ∈ S, (p : ℚ)) = (n : ℚ) := by
      rw [hn_prod]; push_cast; rfl
    have htot_cast : (∏ p ∈ S, ((p : ℚ) - 1)) = (n.totient : ℚ) := by
      rw [htot_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (le_trans (by norm_num) (hS2 p hp))]; simp
    rw [hn_cast, htot_cast]
    have hkn : n.totient * k < n := by omega
    have hkn' : (k : ℚ) * (n.totient : ℚ) < (n : ℚ) := by
      have : ((k * n.totient : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast (by linarith : k * n.totient < n)
      push_cast at this; exact this
    exact hkn'
  -- Step 7: Case split on 3 ∈ S vs 3 ∉ S!
  by_cases h3 : 3 ∈ S
  · -- Case A: 3 ∈ S ⇒ k ≡ 1 (mod 3) ⇒ k ≥ 4!
    have hq_mod3 : ∀ q ∈ S.erase 3, (q - 1) % 3 = 1 := by
      intro q hq
      have hqS := Finset.mem_of_mem_erase hq
      have hq3 := Finset.ne_of_mem_erase hq
      have h3ndvd_q : ¬ (3 ∣ q) := fun h => hq3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS_prime q hqS)).mp h).symm)
      have h3ndvd_q1 : ¬ (3 ∣ q - 1) := hno_div 3 h3 q hqS
      have hq2 := hS2 q hqS
      omega
    have htot_mod3 : n.totient % 3 = 2 := by
      rw [htot_prod, ← Finset.mul_prod_erase S (fun p => p - 1) h3]
      rw [Nat.mul_mod, prod_mod_three_eq_one (S.erase 3) (fun p => p - 1) hq_mod3]
    have hsub_mod3 : (n - 1) % 3 = 2 := by
      have h3n := hS_dvd 3 h3
      omega
    have hk_mod3 : k % 3 = 1 := by
      have h1 : (n.totient * k) % 3 = 2 := by rw [← hk]; exact hsub_mod3
      rw [Nat.mul_mod, htot_mod3] at h1
      omega
    have hk_ge4 : (4 : ℚ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    let L0 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}
    have hle := prod_ratio_le_of_cutoff S L0 23 (by norm_num)
      (by simpa [L0] using hcard) hS2
      (by intro q hq; simp only [L0, Finset.mem_insert, Finset.mem_singleton] at hq; omega)
      (by intro q hq; simp only [L0, Finset.mem_insert, Finset.mem_singleton] at hq; omega)
      (fun p hp hpL => prime_ge_23_of_not_mem p (hS_prime p hp) (fun h => h2_not (h ▸ hp)) hpL)
    have hL0_lt : (∏ q ∈ L0, (q : ℚ) / ((q : ℚ) - 1)) < 4 := by
      norm_num [L0]
    linarith
  · -- Case B: 3 ∉ S ⇒ split on 5 ∈ S vs 5 ∉ S!
    have hk_ge2' : (2 : ℚ) ≤ k := by exact_mod_cast hk_ge2
    by_cases h5 : 5 ∈ S
    · -- 5 ∈ S ⇒ 11 ∉ S (since 5 ∣ 11 - 1)
      have h11_not : 11 ∉ S := fun h11 => hno_div 5 h5 11 h11 ⟨2, by norm_num⟩
      let L2 : Finset ℕ := {5, 7, 13, 17, 19, 23, 29}
      have hle := prod_ratio_le_of_cutoff S L2 31 (by norm_num)
        (by simpa [L2] using hcard) hS2
        (by intro q hq; simp only [L2, Finset.mem_insert, Finset.mem_singleton] at hq; omega)
        (by intro q hq; simp only [L2, Finset.mem_insert, Finset.mem_singleton] at hq; omega)
        (fun p hp hpL => prime_ge_31_of_not_mem_2 p (hS_prime p hp)
          (fun h => h2_not (h ▸ hp)) (fun h => h3 (h ▸ hp)) (fun h => h11_not (h ▸ hp)) hpL)
      have hL2_lt : (∏ q ∈ L2, (q : ℚ) / ((q : ℚ) - 1)) < 2 := by
        norm_num [L2]
      linarith
    · -- 5 ∉ S
      let L1 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}
      have hle := prod_ratio_le_of_cutoff S L1 31 (by norm_num)
        (by simpa [L1] using hcard) hS2
        (by intro q hq; simp only [L1, Finset.mem_insert, Finset.mem_singleton] at hq; omega)
        (by intro q hq; simp only [L1, Finset.mem_insert, Finset.mem_singleton] at hq; omega)
        (fun p hp hpL => prime_ge_31_of_not_mem_1 p (hS_prime p hp)
          (fun h => h2_not (h ▸ hp)) (fun h => h3 (h ▸ hp)) (fun h => h5 (h ▸ hp)) hpL)
      have hL1_lt : (∏ q ∈ L1, (q : ℚ) / ((q : ℚ) - 1)) < 2 := by
        norm_num [L1]
      linarith

end Erdos828R2H1

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2.H1 :=
  Erdos828R2H1.main
