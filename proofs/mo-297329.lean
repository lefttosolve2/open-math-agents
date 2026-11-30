import OMAStatements.S_mo_297329

-- Credit: @faddat

open Polynomial in
theorem OMA.aux_rev_prod (s : Finset ℕ) (f : ℕ → ℤ[X]) :
    (∏ d ∈ s, f d).reverse = ∏ d ∈ s, (f d).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reverse, reflect_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih]

open Polynomial in
theorem OMA.aux_rev_X_pow_sub_one (n : ℕ) :
    ((X : ℤ[X]) ^ n - 1).reverse = -(X ^ n - 1) := by
  have hd : ((X : ℤ[X]) ^ n - 1).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (R := ℤ) (n := n) (r := 1)
  rw [reverse, hd, reflect_sub, reflect_monomial, reflect_one, revAt_le le_rfl]
  simp

open Polynomial in
theorem OMA.aux_palin : ∀ n : ℕ, 2 ≤ n → (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hpos : 0 < n := by omega
  have h1 := prod_cyclotomic_eq_X_pow_sub_one hpos ℤ
  rw [← Nat.cons_self_properDivisors hpos.ne', Finset.prod_cons] at h1
  have h1mem : 1 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨one_dvd n, by omega⟩
  have hrevP : (∏ d ∈ n.properDivisors, cyclotomic d ℤ).reverse =
      -(∏ d ∈ n.properDivisors, cyclotomic d ℤ) := by
    rw [OMA.aux_rev_prod]
    rw [← Finset.insert_erase h1mem, Finset.prod_insert (Finset.notMem_erase _ _),
      Finset.prod_insert (Finset.notMem_erase _ _)]
    have h : ∏ d ∈ n.properDivisors.erase 1, (cyclotomic d ℤ).reverse =
        ∏ d ∈ n.properDivisors.erase 1, cyclotomic d ℤ := by
      apply Finset.prod_congr rfl
      intro d hd
      rw [Finset.mem_erase, Nat.mem_properDivisors] at hd
      have : 0 < d := Nat.pos_of_dvd_of_pos hd.2.1 hpos
      exact ih d hd.2.2 (by omega)
    rw [h, cyclotomic_one]
    have h' : ((X : ℤ[X]) - 1).reverse = -(X - 1) := by
      simpa using OMA.aux_rev_X_pow_sub_one 1
    rw [h']
    ring
  have h2 := congrArg reverse h1
  rw [reverse_mul_of_domain, hrevP, OMA.aux_rev_X_pow_sub_one n, ← h1] at h2
  have hP0 : (∏ d ∈ n.properDivisors, cyclotomic d ℤ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun d _ => cyclotomic_ne_zero d ℤ)
  have h3 : (cyclotomic n ℤ).reverse * (∏ d ∈ n.properDivisors, cyclotomic d ℤ) =
      cyclotomic n ℤ * (∏ d ∈ n.properDivisors, cyclotomic d ℤ) := by
    linear_combination -h2
  exact mul_right_cancel₀ hP0 h3

theorem OMA.aux_sym_sum (m : ℕ) (f : ℕ → ℤ) (h : ∀ i, i ≤ 2 * m → f (2 * m - i) = f i) :
    ∑ i ∈ Finset.range (2 * m + 1), f i = f m + 2 * ∑ i ∈ Finset.range m, f i := by
  have e : 2 * m + 1 = m + 1 + m := by omega
  rw [e, Finset.sum_range_add, Finset.sum_range_succ]
  have h' : ∑ x ∈ Finset.range m, f (m + 1 + x) = ∑ x ∈ Finset.range m, f x := by
    rw [← Finset.sum_range_reflect f m]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    have h'' := h (m + 1 + x) (by omega)
    rw [← h'']
    congr 1
    omega
  rw [h']
  ring

open Polynomial in
theorem OMA.aux_odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd ((cyclotomic n ℤ).eval 1)) :
    Odd (cyclotomic n ℤ).support.card := by
  classical
  obtain ⟨m, hm⟩ := Nat.totient_even (show 2 < n by omega)
  have hdeg : (cyclotomic n ℤ).natDegree = 2 * m := by
    rw [natDegree_cyclotomic]
    omega
  have hpal := OMA.aux_palin n (by omega)
  have hsym : ∀ i, i ≤ 2 * m →
      (cyclotomic n ℤ).coeff (2 * m - i) = (cyclotomic n ℤ).coeff i := by
    intro i hi
    have h := coeff_reverse (cyclotomic n ℤ) i
    rw [hpal, hdeg, revAt_le hi] at h
    exact h.symm
  have hev : (cyclotomic n ℤ).eval 1 =
      ∑ i ∈ Finset.range (2 * m + 1), (cyclotomic n ℤ).coeff i := by
    rw [eval_eq_sum_range, hdeg]
    simp
  rw [hev, OMA.aux_sym_sum m _ hsym] at hodd
  have hmid : (cyclotomic n ℤ).coeff m ≠ 0 := by
    intro h0
    rw [h0] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  have hsupp : (cyclotomic n ℤ).support =
      (Finset.range (2 * m + 1)).filter (fun i => (cyclotomic n ℤ).coeff i ≠ 0) := by
    ext i
    simp only [mem_support_iff, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      have := le_natDegree_of_ne_zero h
      exact ⟨by omega, h⟩
    · exact fun h => h.2
  have hcard : ((cyclotomic n ℤ).support.card : ℤ) =
      ∑ i ∈ Finset.range (2 * m + 1), (if (cyclotomic n ℤ).coeff i ≠ 0 then (1 : ℤ) else 0) := by
    rw [hsupp, Finset.card_filter]
    push_cast
    rfl
  have h3 := OMA.aux_sym_sum m (fun i => if (cyclotomic n ℤ).coeff i ≠ 0 then (1 : ℤ) else 0)
    (by intro i hi; simp only [hsym i hi])
  rw [← hcard] at h3
  simp only [hmid, ne_eq, not_false_eq_true, if_true] at h3
  have h4 : Odd ((cyclotomic n ℤ).support.card : ℤ) := ⟨_, by rw [h3]; ring⟩
  exact_mod_cast h4

open Polynomial in
theorem OMA.aux_ne_four (n : ℕ) : (cyclotomic n ℤ).support.card ≠ 4 := by
  classical
  have hbin : ∀ (a b : ℤ[X]), a.support.card ≤ 1 → b.support.card ≤ 1 →
      (a + b).support.card ≠ 4 := by
    intro a b ha hb h
    have h1 := Finset.card_le_card (support_add (p := a) (q := b))
    have h2 := Finset.card_union_le a.support b.support
    omega
  have hX : ∀ j : ℕ, ((X : ℤ[X]) ^ j).support.card ≤ 1 := by
    intro j
    simp
  have h1c : ((1 : ℤ[X])).support.card ≤ 1 := by
    simpa using hX 0
  have hneg1 : ((-1 : ℤ[X])).support.card ≤ 1 := by
    rw [support_neg]
    exact h1c
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [cyclotomic_zero]
    omega
  by_cases hex : ∃ p k : ℕ, p.Prime ∧ p ^ k = n
  · obtain ⟨p, k, hp, rfl⟩ := hex
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, cyclotomic_one, sub_eq_add_neg]
      exact hbin _ _ (by simp) hneg1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rcases hp.eq_two_or_odd' with rfl | hpodd
      · rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
          Finset.sum_range_one, pow_zero, pow_one]
        exact hbin _ _ h1c (hX _)
      · have : Fact p.Prime := ⟨hp⟩
        have hev : (cyclotomic (p ^ (k + 1)) ℤ).eval 1 = (p : ℤ) :=
          eval_one_cyclotomic_prime_pow k
        have h3 : 3 ≤ p ^ (k + 1) := by
          have hp3 : 3 ≤ p := by
            have := hp.two_le
            rcases hpodd with ⟨t, ht⟩
            omega
          calc 3 ≤ p := hp3
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
        have hodd : Odd ((cyclotomic (p ^ (k + 1)) ℤ).eval 1) := by
          rw [hev]
          exact_mod_cast hpodd
        have := OMA.aux_odd _ h3 hodd
        intro h4
        rw [h4] at this
        exact absurd this (by decide)
  · rcases Nat.lt_or_ge n 3 with hlt | hge
    · exfalso
      interval_cases n
      · exact hex ⟨2, 0, Nat.prime_two, by norm_num⟩
      · exact hex ⟨2, 1, Nat.prime_two, by norm_num⟩
    · have hev : (cyclotomic n ℤ).eval 1 = 1 :=
        eval_one_cyclotomic_not_prime_pow (fun {p} hp k hpk => hex ⟨p, k, hp, hpk⟩)
      have hodd : Odd ((cyclotomic n ℤ).eval 1) := by
        rw [hev]
        exact odd_one
      have := OMA.aux_odd _ hge hodd
      intro h4
      rw [h4] at this
      exact absurd this (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297329.main) := by
  intro h
  have h4 := h 4 (by norm_num)
  have hempty : {n : ℕ | (Polynomial.cyclotomic n ℤ).support.card = 4} = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.2 (fun n hn => OMA.aux_ne_four n hn)
  rw [hempty] at h4
  exact Set.finite_empty.not_infinite h4
