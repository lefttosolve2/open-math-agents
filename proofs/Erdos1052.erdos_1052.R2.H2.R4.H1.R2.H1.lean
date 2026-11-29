import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R4.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R2
-- Credit: @tarnhold

private lemma odd_prod_finset {f : ℕ → ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, Odd (f p)) :
    Odd (∏ p ∈ S, f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

private lemma sum_divisors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ j ∈ (∏ p ∈ S, p).divisors, j = ∏ p ∈ S, (1 + p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP (hsP p hp)).mpr hne
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    have h1 : ∑ j ∈ (a * ∏ p ∈ s, p).divisors, j = ArithmeticFunction.sigma 1 (a * ∏ p ∈ s, p) := by
      simp [ArithmeticFunction.sigma_apply]
    have h2 : ∑ j ∈ (∏ p ∈ s, p).divisors, j = ArithmeticFunction.sigma 1 (∏ p ∈ s, p) := by
      simp [ArithmeticFunction.sigma_apply]
    have h3 : ArithmeticFunction.sigma 1 a = 1 + a := by
      rw [ArithmeticFunction.sigma_one_apply, haP.divisors]
      rw [Finset.sum_pair haP.ne_one.symm]
    rw [h1, hmul.map_mul_of_coprime hcop, h3, ← h2, ih hsP]

private lemma factorization_prod_prime_pow (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hne1 : a ^ e a ≠ 0 := pow_ne_zero _ haP.ne_zero
    have hne2 : ∏ p ∈ s, p ^ e p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hsP p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.factorization_mul hne1 hne2, Finsupp.add_apply,
      haP.factorization_pow, Finsupp.single_apply, ih hsP]
    by_cases hqa : q = a
    · subst hqa
      simp [ha]
    · have h1 : a ≠ q := Ne.symm hqa
      simp [hqa, h1]

private lemma tree_balance (T : ℕ →* ℕ) (hT2 : T 2 = 2) (hTnz : ∀ n, n ≠ 0 → T n ≠ 0)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ x : ℕ, x ≠ 0 →
      x * ((T x).factorization.prod (fun p e => if p = 2 then 1 else (1 + p) ^ e)) = T x := by
  let F : ℕ → ℕ := fun n =>
    (T n).factorization.prod (fun p e => if p = 2 then 1 else (1 + p) ^ e)
  have hF_mul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → F (a * b) = F a * F b := by
    intro a b ha hb
    dsimp [F]
    rw [map_mul, Nat.factorization_mul (hTnz a ha) (hTnz b hb)]
    refine Finsupp.prod_add_index' (fun p => by split_ifs <;> simp) (fun p e1 e2 => ?_)
    split_ifs
    · ring
    · rw [pow_add]
  have hF2 : 2 * F 2 = T 2 := by
    dsimp [F]
    rw [hT2, Nat.prime_two.factorization, Finsupp.prod_single_index (by simp)]
    simp
  change ∀ x : ℕ, x ≠ 0 → x * F x = T x
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx0
    by_cases hx1 : x = 1
    · subst hx1
      dsimp [F]
      simp
    by_cases hx2 : x = 2
    · subst hx2
      exact hF2
    let p : ℕ := x.minFac
    have hpP : Nat.Prime p := Nat.minFac_prime hx1
    by_cases hxp : x = p
    · have hxP : Nat.Prime x := hxp ▸ hpP
      have hx3 : 3 ≤ x := by
        have := hxP.two_le
        omega
      have hxOdd : Odd x := hxP.odd_of_ne_two (by omega)
      let m : ℕ := (1 + x) / 2
      have hm_eq : 1 + x = 2 * m := by
        obtain ⟨k, hk⟩ := hxOdd
        dsimp [m]
        omega
      have hm_lt : m < x := by omega
      have hm_ne0 : m ≠ 0 := by omega
      have hFm : m * F m = T m := ih m hm_lt hm_ne0
      have hF1x : (1 + x) * F (1 + x) = T (1 + x) := by
        rw [hm_eq, hF_mul 2 m (by decide) hm_ne0, map_mul]
        calc
          2 * m * (F 2 * F m) = (2 * F 2) * (m * F m) := by ring
          _ = T 2 * T m := by rw [hF2, hFm]
      have hFx : F x = (1 + x) * F (1 + x) := by
        dsimp [F]
        rw [hTp x hxP hx3, Nat.factorization_mul hxP.ne_zero (hTnz (1 + x) (by omega))]
        rw [Finsupp.prod_add_index' (fun q => by split_ifs <;> simp)
          (fun q e1 e2 => by split_ifs <;> simp [pow_add])]
        rw [hxP.factorization, Finsupp.prod_single_index (by split_ifs <;> simp)]
        have hxne2 : x ≠ 2 := by omega
        simp [hxne2]
      calc
        x * F x = x * ((1 + x) * F (1 + x)) := by rw [hFx]
        _ = x * T (1 + x) := by rw [hF1x]
        _ = T x := (hTp x hxP hx3).symm
    · have hpdvd : p ∣ x := Nat.minFac_dvd x
      obtain ⟨y, hy⟩ := hpdvd
      have hp_lt : p < x := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) ⟨y, hy⟩) (Ne.symm hxp)
      have hy_ne0 : y ≠ 0 := by
        intro hy0
        rw [hy0, mul_zero] at hy
        exact hx0 hy
      have hy_lt : y < x := by
        have h2 : 2 ≤ p := hpP.two_le
        have hypos : 0 < y := Nat.pos_of_ne_zero hy_ne0
        nlinarith
      have hFp := ih p hp_lt hpP.ne_zero
      have hFy := ih y hy_lt hy_ne0
      rw [hy, hF_mul p y hpP.ne_zero hy_ne0, map_mul]
      calc
        p * y * (F p * F y) = (p * F p) * (y * F y) := by ring
        _ = T p * T y := by rw [hFp, hFy]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R2.H1 := by
  classical
  intro T hT2 hTnz hTp x B hx0 hB0 hbound
  let O : Finset ℕ := (T x).primeFactors.erase 2
  have hO_prime : ∀ p ∈ O, Nat.Prime p ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩
  have hO_pos : ∀ p ∈ O, 1 ≤ (T x).factorization p := by
    intro p hp
    have hpF := Finset.mem_of_mem_erase hp
    have hpP := Nat.prime_of_mem_primeFactors hpF
    have hpdvd := Nat.dvd_of_mem_primeFactors hpF
    exact hpP.factorization_pos_of_dvd (hTnz x hx0) hpdvd
  let s : ℕ := ∏ p ∈ O, p
  let d : ℕ := ∏ p ∈ O, p ^ ((T x).factorization p - 1)
  have hs0 : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hO_prime p hp).1.ne_zero
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hO_prime p hp).1.ne_zero
  have hd_fac : ∀ q : ℕ, d.factorization q = if q ∈ O then (T x).factorization q - 1 else 0 :=
    factorization_prod_prime_pow O (fun p => (T x).factorization p - 1) (fun p hp => (hO_prime p hp).1)
  have hs_fac : ∀ q : ℕ, s.factorization q = if q ∈ O then 1 else 0 := by
    intro q
    have h := factorization_prod_prime_pow O (fun _ => 1) (fun p hp => (hO_prime p hp).1) q
    simpa [s] using h
  have hd_dvd : d ∣ B := by
    refine (Nat.factorization_le_iff_dvd hd0 hB0).mp fun q => ?_
    rw [hd_fac q]
    split_ifs with hq
    · have hle := hbound q (hO_prime q hq).1 (hO_prime q hq).2
      omega
    · exact Nat.zero_le _
  have hd_odd : Odd d :=
    odd_prod_finset fun p hp =>
      ((hO_prime p hp).1.odd_of_ne_two (hO_prime p hp).2).pow
  have hs_odd : Odd s :=
    odd_prod_finset fun p hp =>
      (hO_prime p hp).1.odd_of_ne_two (hO_prime p hp).2
  have hs_sqfree : Squarefree s := by
    refine (Nat.squarefree_iff_factorization_le_one hs0).mpr fun q => ?_
    rw [hs_fac q]
    split_ifs <;> omega
  have hTx_eq : T x = 2 ^ ((T x).factorization 2) * d * s := by
    have hrhs0 : 2 ^ ((T x).factorization 2) * d * s ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) hd0) hs0
    apply Nat.eq_of_factorization_eq (hTnz x hx0) hrhs0
    intro q
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) hd0) hs0,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hd0,
      Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_apply, hd_fac q, hs_fac q]
    by_cases hq2 : q = 2
    · subst hq2
      have h2notO : (2 : ℕ) ∉ O := Finset.notMem_erase 2 _
      simp [h2notO]
    · have h2neq : (2 : ℕ) ≠ q := Ne.symm hq2
      by_cases hqO : q ∈ O
      · have hpos := hO_pos q hqO
        simp only [h2neq, ↓reduceIte, hqO, zero_add]
        omega
      · simp only [h2neq, ↓reduceIte, hqO, add_zero]
        by_contra hne0
        have hqF : q ∈ (T x).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by
            by_contra hnp
            exact hne0 (Nat.factorization_eq_zero_of_not_prime _ hnp),
            Nat.dvd_of_factorization_pos hne0, hTnz x hx0⟩
        exact hqO (Finset.mem_erase.mpr ⟨hq2, hqF⟩)
  have hF_eq :
      (T x).factorization.prod (fun p e => if p = 2 then 1 else (1 + p) ^ e) =
        (∏ p ∈ d.primeFactors, (1 + p) ^ d.factorization p) * (∑ j ∈ s.divisors, j) := by
    rw [sum_divisors_prod_primes O (fun p hp => (hO_prime p hp).1)]
    have hd_pf : d.primeFactors ⊆ O := by
      intro p hp
      have hpos : 0 < d.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
      rw [hd_fac p] at hpos
      split_ifs at hpos with hpO
      · exact hpO
      · omega
    have hd_prod :
        ∏ p ∈ d.primeFactors, (1 + p) ^ d.factorization p =
          ∏ p ∈ O, (1 + p) ^ ((T x).factorization p - 1) := by
      rw [Finset.prod_subset hd_pf]
      · refine Finset.prod_congr rfl fun p hp => ?_
        rw [hd_fac p, if_pos hp]
      · intro p hpO hpnot
        have hfac0 : d.factorization p = 0 := by
          by_contra hne
          exact hpnot (Nat.mem_primeFactors.mpr
            ⟨(hO_prime p hpO).1, Nat.dvd_of_factorization_pos hne, hd0⟩)
        rw [hfac0, pow_zero]
    rw [hd_prod, ← Finset.prod_mul_distrib]
    have hO_prod :
        ∏ p ∈ O, (1 + p) ^ ((T x).factorization p - 1) * (1 + p) =
          ∏ p ∈ O, (1 + p) ^ (T x).factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpos := hO_pos p hp
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [hO_prod]
    rw [Finsupp.prod, Nat.support_factorization]
    have hsub : O ⊆ (T x).primeFactors := Finset.erase_subset 2 _
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_neg (hO_prime p hp).2]
    · intro p hpF hpnotO
      have hp2 : p = 2 := by
        by_contra hne
        exact hpnotO (Finset.mem_erase.mpr ⟨hne, hpF⟩)
      rw [if_pos hp2]
  refine ⟨d, s, hd_dvd, hd_odd, hs_odd, hs_sqfree, ?_⟩
  have hbal := tree_balance T hT2 hTnz hTp x hx0
  rw [hF_eq, hTx_eq] at hbal
  linarith
