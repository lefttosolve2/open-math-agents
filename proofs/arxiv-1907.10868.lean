import OMAStatements.S_arxiv_1907_10868

open OMA.S_arxiv_1907_10868

private lemma m_odd : ∀ j : ℕ, m j % 2 = 1 := by
  intro j
  cases j with
  | zero => simp [m]
  | succ j =>
    unfold m
    have hprod : ∀ (s : Finset (Fin (j + 1))), (∏ l ∈ s, (2 * m l ^ 4 + 1)) % 2 = 1 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Nat.mul_mod, ih]
        omega
    exact hprod Finset.univ

private lemma term_mod_four (j : ℕ) : (2 * m j ^ 4 + 1) % 4 = 3 := by
  have hodd : m j % 2 = 1 := m_odd j
  have hq : ∃ t : ℕ, m j = 2 * t + 1 := ⟨m j / 2, by omega⟩
  rcases hq with ⟨t, ht⟩
  rw [ht]
  have h4 : 2 * (2 * t + 1) ^ 4 + 1 = 4 * (8 * t ^ 4 + 16 * t ^ 3 + 12 * t ^ 2 + 4 * t) + 3 := by
    ring
  rw [h4]
  omega

private lemma term_coprime {j k : ℕ} (hjk : j < k) :
    Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
  have hdvd : (2 * m j ^ 4 + 1) ∣ m k := by
    cases k with
    | zero => omega
    | succ k' =>
      conv_rhs => unfold m
      have hmem : (⟨j, hjk⟩ : Fin (k' + 1)) ∈ Finset.univ := Finset.mem_univ _
      exact Finset.dvd_prod_of_mem (fun l : Fin (k' + 1) => 2 * m l ^ 4 + 1) hmem
  have hdvd4 : (2 * m j ^ 4 + 1) ∣ 2 * m k ^ 4 :=
    dvd_mul_of_dvd_right (dvd_pow hdvd (by norm_num : 4 ≠ 0)) 2
  rw [Nat.coprime_iff_gcd_eq_one]
  have hg1 : Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) ∣ 2 * m j ^ 4 + 1 :=
    Nat.gcd_dvd_left _ _
  have hg2 : Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) ∣ 2 * m k ^ 4 + 1 :=
    Nat.gcd_dvd_right _ _
  have hg3 : Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) ∣ 2 * m k ^ 4 :=
    dvd_trans hg1 hdvd4
  have hg4 : Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) ∣ 1 :=
    (Nat.dvd_add_right hg3).mp hg2
  exact Nat.eq_one_of_dvd_one hg4

private lemma exists_prime_mod_four_three_odd_val {N : ℕ} (hN : N % 4 = 3) :
    ∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ Odd (padicValNat p N) := by
  have hN0 : N ≠ 0 := by omega
  by_contra hall
  push_neg at hall
  have hmod1 : ∀ (L : List ℕ), (∀ p ∈ L, Nat.Prime p ∧ p % 2 = 1) →
      (∀ p : ℕ, p % 4 = 3 → Even (L.count p)) → L.prod % 4 = 1 := by
    intro L
    induction hlen : L.length using Nat.strong_induction_on generalizing L with
    | h len ih =>
      cases L with
      | nil => intro _ _; simp
      | cons a t =>
        intro hp hev
        have ha_p : Nat.Prime a := (hp a List.mem_cons_self).1
        have ha_odd : a % 2 = 1 := (hp a List.mem_cons_self).2
        by_cases ha3 : a % 4 = 3
        · have hcnt : Even ((a :: t).count a) := hev a ha3
          have hmem_t : a ∈ t := by
            by_contra hnot
            have h0 : t.count a = 0 := List.count_eq_zero.mpr hnot
            rw [List.count_cons_self, h0] at hcnt
            exact Nat.not_even_one hcnt
          obtain ⟨t1, t2, rfl⟩ := List.append_of_mem hmem_t
          let t' := t1 ++ t2
          have ht'_len : t'.length < len := by
            simp [t', ← hlen]
          have ht'_p : ∀ p ∈ t', Nat.Prime p ∧ p % 2 = 1 := fun p hp' => by
            apply hp p
            simp [t'] at hp' ⊢
            tauto
          have ht'_ev : ∀ p : ℕ, p % 4 = 3 → Even (t'.count p) := by
            intro p hp3
            have horig := hev p hp3
            have hsplit : (a :: (t1 ++ a :: t2)).count p = t'.count p + if a = p then 2 else 0 := by
              simp [t', List.count_cons, List.count_append, beq_iff_eq]
              split_ifs <;> omega
            rw [hsplit] at horig
            split_ifs at horig with hap
            · rcases horig with ⟨k, hk⟩
              exact ⟨k - 1, by omega⟩
            · simpa using horig
          have hsub_mod := ih t'.length ht'_len t' rfl ht'_p ht'_ev
          have hprod_eq : (a :: (t1 ++ a :: t2)).prod = a * a * t'.prod := by
            simp [t', List.prod_cons, List.prod_append]
            ring
          rw [hprod_eq, Nat.mul_mod, Nat.mul_mod a a, ha3, hsub_mod]
        · have ha1 : a % 4 = 1 := by omega
          have ht_len : t.length < len := by simp [← hlen]
          have ht_p : ∀ p ∈ t, Nat.Prime p ∧ p % 2 = 1 := fun p hp' =>
            hp p (List.mem_cons_of_mem a hp')
          have ht_ev : ∀ p : ℕ, p % 4 = 3 → Even (t.count p) := by
            intro p hp3
            have horig := hev p hp3
            have hne : a ≠ p := by intro h; subst h; exact ha3 hp3
            simp [List.count_cons, beq_iff_eq, hne] at horig
            exact horig
          have hsub_mod := ih t.length ht_len t rfl ht_p ht_ev
          rw [List.prod_cons, Nat.mul_mod, ha1, hsub_mod]
  have hfac_prod : N.primeFactorsList.prod = N := Nat.prod_primeFactorsList hN0
  have hfac_p : ∀ p ∈ N.primeFactorsList, Nat.Prime p ∧ p % 2 = 1 := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp
    have hodd : p % 2 = 1 := by
      by_contra hnot
      have h2 : p % 2 = 0 := by omega
      have hp2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
      have hN2 : 2 ∣ N := dvd_trans hp2 hdvd
      omega
    exact ⟨hprime, hodd⟩
  have hfac_ev : ∀ p : ℕ, p % 4 = 3 → Even (N.primeFactorsList.count p) := by
    intro p hp3
    by_cases hp_prime : Nat.Prime p
    · haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
      have hval_eq : N.primeFactorsList.count p = padicValNat p N := by
        rw [Nat.primeFactorsList_count_eq, Nat.factorization_def N hp_prime]
      rw [hval_eq]
      exact Nat.not_odd_iff_even.mp (hall p hp_prime hp3)
    · have h0 : N.primeFactorsList.count p = 0 := List.count_eq_zero.mpr (fun h =>
        hp_prime (Nat.prime_of_mem_primeFactorsList h))
      rw [h0]
      exact ⟨0, rfl⟩
  have h1 := hmod1 N.primeFactorsList hfac_p hfac_ev
  rw [hfac_prod] at h1
  omega

private lemma prime_mod_four_three_dvd_of_sq_add_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    {a b : ℤ} (hdvd : (p : ℤ) ∣ a ^ 2 + b ^ 2) : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have h0 : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).mpr hdvd
    push_cast at this
    exact this
  have hnot_sq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    intro h
    exact h (by omega)
  have ha0 : (a : ZMod p) = 0 := by
    by_contra hane
    have hb0 : (b : ZMod p) ^ 2 = -((a : ZMod p) ^ 2) := by linear_combination h0
    apply hnot_sq
    refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
    have ha_inv : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hane
    calc -1 = -((a : ZMod p) ^ 2) * ((a : ZMod p)⁻¹) ^ 2 := by
            rw [neg_mul, ← mul_pow, ha_inv, one_pow]
      _ = (b : ZMod p) ^ 2 * ((a : ZMod p)⁻¹) ^ 2 := by rw [← hb0]
      _ = ((b : ZMod p) * (a : ZMod p)⁻¹) * ((b : ZMod p) * (a : ZMod p)⁻¹) := by ring
  have hb0 : (b : ZMod p) = 0 := by
    rw [ha0, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h0
    exact sq_eq_zero_iff.mp h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0⟩

private lemma not_sum_two_sq_of_odd_val {p M : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3)
    (hM0 : M ≠ 0) (hodd : Odd (padicValNat p M)) :
    ¬ ∃ x y : ℚ, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = (M : ℚ) := by
  rintro ⟨x, y, hxy, heq⟩
  have hInt : ∃ a b c : ℤ, c ≠ 0 ∧ a ^ 2 + b ^ 2 = (M : ℤ) * c ^ 2 := by
    let d : ℕ := x.den * y.den
    have hd : d ≠ 0 := Nat.mul_ne_zero x.den_nz y.den_nz
    let a : ℤ := x.num * (y.den : ℤ)
    let b : ℤ := y.num * (x.den : ℤ)
    let c : ℤ := (d : ℤ)
    refine ⟨a, b, c, Nat.cast_ne_zero.mpr hd, ?_⟩
    have hx : x = (a : ℚ) / (c : ℚ) := by
      have hx' := x.num_div_den
      have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      dsimp [a, c, d]
      push_cast
      rw [mul_div_mul_right _ _ hy0, hx']
    have hy : y = (b : ℚ) / (c : ℚ) := by
      have hy' := y.num_div_den
      have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      dsimp [b, c, d]
      push_cast
      rw [mul_comm (x.den : ℚ) (y.den : ℚ), mul_div_mul_right _ _ hx0, hy']
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast Nat.cast_ne_zero.mpr hd
    rw [hx, hy] at heq
    have hq : ((a ^ 2 + b ^ 2 : ℤ) : ℚ) = (((M : ℤ) * c ^ 2 : ℤ) : ℚ) := by
      push_cast
      field_simp [hcQ] at heq
      linarith
    exact_mod_cast hq
  obtain ⟨a, b, c, hc0, habc⟩ := hInt
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hev_sq : ∀ m : ℕ, ∀ u v : ℤ, u ^ 2 + v ^ 2 ≠ 0 →
      (u ^ 2 + v ^ 2).natAbs ≤ m → Even (padicValNat p (u ^ 2 + v ^ 2).natAbs) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro u v huv huv_le
      by_cases hd : p ∣ (u ^ 2 + v ^ 2).natAbs
      · have hdZ : (p : ℤ) ∣ u ^ 2 + v ^ 2 := Int.natCast_dvd.mpr hd
        obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := prime_mod_four_three_dvd_of_sq_add_sq hp hp3 hdZ
        have huv' : u' ^ 2 + v' ^ 2 ≠ 0 := by
          intro h0; apply huv; rw [hu', hv']; linear_combination (p : ℤ) ^ 2 * h0
        have hnat : (u ^ 2 + v ^ 2).natAbs = p ^ 2 * (u' ^ 2 + v' ^ 2).natAbs := by
          have : u ^ 2 + v ^ 2 = (p : ℤ) ^ 2 * (u' ^ 2 + v' ^ 2) := by rw [hu', hv']; ring
          rw [this, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hlt : (u' ^ 2 + v' ^ 2).natAbs < m := by
          have hpos' : 0 < (u' ^ 2 + v' ^ 2).natAbs := Int.natAbs_pos.mpr huv'
          have hp_gt1 : 1 < p := hp.one_lt
          have hp2_gt : 1 < p ^ 2 := by nlinarith
          nlinarith
        have hih := ihm _ hlt u' v' huv' le_rfl
        rw [hnat, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) (Int.natAbs_ne_zero.mpr huv'),
          sq, padicValNat.mul hp.ne_zero hp.ne_zero, padicValNat.self hp.one_lt]
        rcases hih with ⟨r, hr⟩
        exact ⟨r + 1, by omega⟩
      · rw [padicValNat.eq_zero_of_not_dvd hd]
        exact ⟨0, rfl⟩
  have hsum_ne : a ^ 2 + b ^ 2 ≠ 0 := by
    rw [habc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hM0) (pow_ne_zero 2 hc0)
  have hev : Even (padicValNat p (a ^ 2 + b ^ 2).natAbs) := hev_sq _ a b hsum_ne le_rfl
  have hred_mc : ((M : ℤ) * c ^ 2).natAbs = M * c.natAbs ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  have hval_rhs : padicValNat p (a ^ 2 + b ^ 2).natAbs =
      padicValNat p M + (padicValNat p c.natAbs + padicValNat p c.natAbs) := by
    rw [habc, hred_mc, padicValNat.mul hM0 (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc0)),
      sq, padicValNat.mul (Int.natAbs_ne_zero.mpr hc0) (Int.natAbs_ne_zero.mpr hc0)]
  rw [hval_rhs] at hev
  rcases hev with ⟨r, hr⟩
  rcases hodd with ⟨k, hk⟩
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  constructor
  · intro j
    obtain ⟨p, hp, hp3, hodd⟩ := exists_prime_mod_four_three_odd_val (term_mod_four j)
    exact not_sum_two_sq_of_odd_val hp hp3 (by omega) hodd
  · intro j k hjk
    have hcop : Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact term_coprime hlt
      · exact (term_coprime hgt).symm
    obtain ⟨p, hp, hp3, hodd⟩ := exists_prime_mod_four_three_odd_val (term_mod_four j)
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    have hp_ndvd_k : ¬ p ∣ (2 * m k ^ 4 + 1) := by
      intro hdvd_k
      have hdvd_j : p ∣ (2 * m j ^ 4 + 1) := by
        have h1 : 1 ≤ padicValNat p (2 * m j ^ 4 + 1) := by rcases hodd with ⟨r, hr⟩; omega
        simpa using (padicValNat_dvd_iff_le (by omega : 2 * m j ^ 4 + 1 ≠ 0)).mpr h1
      have h1 : p ∣ Nat.gcd (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := Nat.dvd_gcd hdvd_j hdvd_k
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hodd_prod : Odd (padicValNat p ((2 * m j ^ 4 + 1) * (2 * m k ^ 4 + 1))) := by
      rw [padicValNat.mul (by omega) (by omega),
        padicValNat.eq_zero_of_not_dvd hp_ndvd_k, add_zero]
      exact hodd
    rintro ⟨x, y, hxy, heq⟩
    have hMk0 : ((2 * m k ^ 4 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply not_sum_two_sq_of_odd_val hp hp3 (Nat.mul_ne_zero (by omega) (by omega)) hodd_prod
    refine ⟨((2 * m k ^ 4 + 1 : ℕ) : ℚ) * x, ((2 * m k ^ 4 + 1 : ℕ) : ℚ) * y, ?_, ?_⟩
    · intro hpair
      apply hxy
      rw [Prod.mk.injEq] at hpair ⊢
      exact ⟨(mul_eq_zero.mp hpair.1).resolve_left hMk0, (mul_eq_zero.mp hpair.2).resolve_left hMk0⟩
    · have h1 : (((2 * m k ^ 4 + 1 : ℕ) : ℚ) * x) ^ 2 + (((2 * m k ^ 4 + 1 : ℕ) : ℚ) * y) ^ 2 =
          ((2 * m k ^ 4 + 1 : ℕ) : ℚ) ^ 2 * (x ^ 2 + y ^ 2) := by ring
      rw [h1, heq, Nat.cast_mul]
      field_simp [hMk0]
