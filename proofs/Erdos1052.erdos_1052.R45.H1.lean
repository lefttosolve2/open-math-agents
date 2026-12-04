import OMAReductions.R_Erdos1052_erdos_1052_R45

private lemma r45_unitary_bij (n : ℕ) (hn : 0 < n) :
    Finset.image (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p) n.primeFactors.powerset =
      n.divisors.filter (fun d => Nat.Coprime d (n / d)) ∧
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p)
      (n.primeFactors.powerset : Set (Finset ℕ)) ∧
    ∀ S ⊆ n.primeFactors, (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  have hn0 : n ≠ 0 := hn.ne'
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.factorization_prod_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hpf_eq : ∀ S : Finset ℕ, S ⊆ n.primeFactors →
      (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_pf : a ∈ n.primeFactors := hS (Finset.mem_insert_self a s)
      have hap : a.Prime := Nat.prime_of_mem_primeFactors ha_pf
      have ha_e : 1 ≤ n.factorization a :=
        Nat.Prime.factorization_pos_of_dvd hap hn0 (Nat.dvd_of_mem_primeFactors ha_pf)
      have hs_sub : s ⊆ n.primeFactors := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have hs_ne0 : ∏ p ∈ s, p ^ n.factorization p ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs_sub hp)).ne_zero
      rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero) hs_ne0,
        Nat.primeFactors_pow _ (by omega), hap.primeFactors, ih hs_sub, Finset.singleton_union]
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p)
      (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    rw [← hpf_eq S₁ (Finset.mem_powerset.mp hS₁), ← hpf_eq S₂ (Finset.mem_powerset.mp hS₂), heq]
  refine ⟨?_, hinj, hpf_eq⟩
  ext d
  rw [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hSub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    set d1 := ∏ p ∈ S, p ^ n.factorization p
    set d2 := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    have hmul : d1 * d2 = n := by rw [← hfac, mul_comm]; exact Finset.prod_sdiff hSub
    have hd1_dvd : d1 ∣ n := ⟨d2, hmul.symm⟩
    have hd1_pos : 0 < d1 := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSub hp)).pos _
    have hdiv_eq : n / d1 = d2 := Nat.eq_of_mul_eq_mul_left hd1_pos (by rw [Nat.mul_div_cancel' hd1_dvd, hmul])
    refine ⟨⟨hd1_dvd, hn0⟩, ?_⟩
    rw [hdiv_eq, Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    let r := (Nat.gcd d1 d2).minFac
    have hrp : r.Prime := Nat.minFac_prime hg1
    have hrd1 : r ∣ d1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hrd2 : r ∣ d2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hrS : r ∈ S := by rw [← hpf_eq S hSub]; exact Nat.mem_primeFactors.mpr ⟨hrp, hrd1, hd1_pos.ne'⟩
    have hd2_pos : 0 < d2 := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
    have hrD : r ∈ n.primeFactors \ S := by
      rw [← hpf_eq (n.primeFactors \ S) Finset.sdiff_subset]
      exact Nat.mem_primeFactors.mpr ⟨hrp, hrd2, hd2_pos.ne'⟩
    exact (Finset.mem_sdiff.mp hrD).2 hrS
  · rintro ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := fun h0 => hn0 (eq_zero_of_zero_dvd (h0 ▸ hdvd))
    have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn0
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
    have hdfac : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
      have := Nat.factorization_prod_pow_eq_self hd0
      rwa [Finsupp.prod, Nat.support_factorization] at this
    conv_rhs => rw [← hdfac]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hnot : ¬ p ∣ n / d := fun hdiv => hpp.not_dvd_one (by
      have := Nat.dvd_gcd hpd hdiv; rwa [hcop.gcd_eq_one] at this)
    have hnmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hnd0 : n / d ≠ 0 := fun h0 => hn0 (by rw [← hnmul, h0, mul_zero])
    rw [← hnmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R45.H1 := by
  classical
  intro n hn
  have hn0 : n ≠ 0 := by omega
  set U := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  set U_even := U.filter (fun d => Even d.primeFactors.card)
  set U_odd := U.filter (fun d => Odd d.primeFactors.card)
  obtain ⟨himg, hinj, hpf_eq⟩ := r45_unitary_bij n (by omega)
  let φ : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  set P_even := n.primeFactors.powerset.filter (fun S => Even S.card)
  set P_odd := n.primeFactors.powerset.filter (fun S => Odd S.card)
  have himg_ev : P_even.image φ = U_even := by
    ext d; rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨S, hS, rfl⟩
      have hSp : S ∈ n.primeFactors.powerset := (Finset.mem_filter.mp hS).1
      have hSe : Even S.card := (Finset.mem_filter.mp hS).2
      refine ⟨by dsimp only [U]; rw [← himg]; exact Finset.mem_image_of_mem φ hSp, ?_⟩
      rwa [hpf_eq S (Finset.mem_powerset.mp hSp)]
    · rintro ⟨hdU, hdev⟩
      dsimp only [U] at hdU
      rw [← himg, Finset.mem_image] at hdU
      obtain ⟨S, hSp, rfl⟩ := hdU
      rw [hpf_eq S (Finset.mem_powerset.mp hSp)] at hdev
      exact ⟨S, Finset.mem_filter.mpr ⟨hSp, hdev⟩, rfl⟩
  have himg_od : P_odd.image φ = U_odd := by
    ext d; rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨S, hS, rfl⟩
      have hSp : S ∈ n.primeFactors.powerset := (Finset.mem_filter.mp hS).1
      have hSo : Odd S.card := (Finset.mem_filter.mp hS).2
      refine ⟨by dsimp only [U]; rw [← himg]; exact Finset.mem_image_of_mem φ hSp, ?_⟩
      rwa [hpf_eq S (Finset.mem_powerset.mp hSp)]
    · rintro ⟨hdU, hdod⟩
      dsimp only [U] at hdU
      rw [← himg, Finset.mem_image] at hdU
      obtain ⟨S, hSp, rfl⟩ := hdU
      rw [hpf_eq S (Finset.mem_powerset.mp hSp)] at hdod
      exact ⟨S, Finset.mem_filter.mpr ⟨hSp, hdod⟩, rfl⟩
  have hne : n.primeFactors.Nonempty :=
    ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩⟩
  obtain ⟨p₀, hp₀⟩ := hne
  let toggle : Finset ℕ → Finset ℕ := fun S => if p₀ ∈ S then S.erase p₀ else insert p₀ S
  have hinv_tog : ∀ S, toggle (toggle S) = S := by
    intro S; dsimp only [toggle]
    by_cases h : p₀ ∈ S
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]
  have hcard_tog : P_even.card = P_odd.card := by
    refine Finset.card_bij (fun S _ => toggle S) ?_ ?_ ?_
    · intro S hS
      have hSp := (Finset.mem_filter.mp hS).1
      have hSe := (Finset.mem_filter.mp hS).2
      have hSub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hSp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · dsimp only [toggle]; split_ifs
        · exact (Finset.erase_subset p₀ S).trans hSub
        · exact Finset.insert_subset hp₀ hSub
      · dsimp only [toggle]; split_ifs with h
        · have hc := Finset.card_erase_add_one h
          obtain ⟨k, hk⟩ := hSe
          exact ⟨k - 1, by omega⟩
        · rw [Finset.card_insert_of_notMem h]
          obtain ⟨k, hk⟩ := hSe; exact ⟨k, by omega⟩
    · intro S₁ _ S₂ _ heq
      have := congrArg toggle heq; rwa [hinv_tog, hinv_tog] at this
    · intro T hT
      have hTp := (Finset.mem_filter.mp hT).1
      have hTo := (Finset.mem_filter.mp hT).2
      have hSub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hTp
      refine ⟨toggle T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, hinv_tog T⟩
      · dsimp only [toggle]; split_ifs
        · exact (Finset.erase_subset p₀ T).trans hSub
        · exact Finset.insert_subset hp₀ hSub
      · dsimp only [toggle]; split_ifs with h
        · have hc := Finset.card_erase_add_one h
          obtain ⟨k, hk⟩ := hTo; exact ⟨k, by omega⟩
        · rw [Finset.card_insert_of_notMem h]
          obtain ⟨k, hk⟩ := hTo; exact ⟨k + 1, by omega⟩
  have hsum_card : P_even.card + P_odd.card = 2 ^ n.primeFactors.card := by
    have hdisj : Disjoint P_even P_odd := Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      (Nat.not_odd_iff_even.mpr h1) h2
    have hunion : P_even ∪ P_odd = n.primeFactors.powerset := by
      ext S; simp only [P_even, P_odd, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.even_or_odd S.card with he | ho
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, ho⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
  have hpf_pos : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
  have hpow2 : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
    have h1 : n.primeFactors.card = (n.primeFactors.card - 1) + 1 := by omega
    conv_lhs => rw [h1]
    rw [pow_succ]; ring
  have hU_ev_card : U_even.card = 2 ^ (n.primeFactors.card - 1) := by
    rw [← himg_ev, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    linarith [hcard_tog, hsum_card, hpow2]
  have hU_od_card : U_odd.card = 2 ^ (n.primeFactors.card - 1) := by
    rw [← himg_od, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    linarith [hcard_tog, hsum_card, hpow2]
  have hdiff_eq : (∑ d ∈ U_even, (d : ℤ)) - (∑ d ∈ U_odd, (d : ℤ)) =
      ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) := by
    have hL : (∑ d ∈ U_even, (d : ℤ)) = ∑ S ∈ P_even, ((φ S : ℕ) : ℤ) := by
      rw [← himg_ev, Finset.sum_image (hinj.mono (Finset.filter_subset _ _))]
    have hR : (∑ d ∈ U_odd, (d : ℤ)) = ∑ S ∈ P_odd, ((φ S : ℕ) : ℤ) := by
      rw [← himg_od, Finset.sum_image (hinj.mono (Finset.filter_subset _ _))]
    rw [hL, hR]
    have hprod_sub : ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) =
        ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, (-(p : ℤ) ^ n.factorization p) := by
      have := Finset.prod_one_add (s := n.primeFactors) (f := fun p : ℕ => -(p : ℤ) ^ n.factorization p)
      simpa [sub_eq_add_neg] using this
    rw [hprod_sub]
    have hdisj : Disjoint P_even P_odd := Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      (Nat.not_odd_iff_even.mpr h1) h2
    have hunion : P_even ∪ P_odd = n.primeFactors.powerset := by
      ext S; simp only [P_even, P_odd, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.even_or_odd S.card with he | ho
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, ho⟩
    rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hSe : Even S.card := (Finset.mem_filter.mp hS).2
      simp only [φ, Nat.cast_prod, Nat.cast_pow]
      rw [Finset.prod_neg, hSe.neg_one_pow, one_mul]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSo : Odd S.card := (Finset.mem_filter.mp hS).2
      simp only [φ, Nat.cast_prod, Nat.cast_pow]
      rw [Finset.prod_neg, hSo.neg_one_pow, neg_one_mul]
  refine ⟨hU_ev_card, hU_od_card, hdiff_eq, fun h4 hfac hsum2n => ?_⟩
  have hsum_split : (∑ d ∈ U_even, (d : ℤ)) + (∑ d ∈ U_odd, (d : ℤ)) = 2 * (n : ℤ) := by
    have hdisj : Disjoint U_even U_odd := Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      (Nat.not_odd_iff_even.mpr h1) h2
    have hunion : U_even ∪ U_odd = U := by
      ext d; simp only [U_even, U_odd, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases Nat.even_or_odd d.primeFactors.card with he | ho
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, ho⟩
    have hnat : (∑ d ∈ U_even, d) + (∑ d ∈ U_odd, d) = 2 * n := by
      rw [← Finset.sum_union hdisj, hunion, hsum2n]
    have hnat_z : (((∑ d ∈ U_even, d) + (∑ d ∈ U_odd, d) : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) := by
      exact_mod_cast hnat
    simpa using hnat_z
  have h2ev : 2 * (∑ d ∈ U_even, (d : ℤ)) =
      2 * (n : ℤ) + ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) := by linarith
  have h2od : 2 * (∑ d ∈ U_odd, (d : ℤ)) =
      2 * (n : ℤ) - ∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p) := by linarith
  have habs_lt : |∏ p ∈ n.primeFactors, ((1 : ℤ) - (p : ℤ) ^ n.factorization p)| < (n : ℤ) := by
    rw [Finset.abs_prod]
    have hlt_prod : ∏ p ∈ n.primeFactors, |(1 : ℤ) - (p : ℤ) ^ n.factorization p| <
        ∏ p ∈ n.primeFactors, ((p : ℤ) ^ n.factorization p) := by
      apply Finset.prod_lt_prod_of_nonempty
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have he1 := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
        have hpe2 : 2 ≤ p ^ n.factorization p := by
          have h1 := Nat.pow_le_pow_right hpp.pos he1
          rw [pow_one] at h1; exact le_trans hpp.two_le h1
        have hpe2z : (2 : ℤ) ≤ (p : ℤ) ^ n.factorization p := by exact_mod_cast hpe2
        rw [abs_of_neg (by linarith)]; linarith
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have he1 := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
        have hpe2 : 2 ≤ p ^ n.factorization p := by
          have h1 := Nat.pow_le_pow_right hpp.pos he1
          rw [pow_one] at h1; exact le_trans hpp.two_le h1
        have hpe2z : (2 : ℤ) ≤ (p : ℤ) ^ n.factorization p := by exact_mod_cast hpe2
        rw [abs_of_neg (by linarith)]; linarith
      · exact ⟨p₀, hp₀⟩
    have hrhs : ∏ p ∈ n.primeFactors, ((p : ℤ) ^ n.factorization p) = (n : ℤ) := by exact_mod_cast hfac
    rwa [hrhs] at hlt_prod
  have hbnd := abs_lt.mp habs_lt
  have hev_lo : n < 2 * ∑ d ∈ U_even, d := by
    have : (n : ℤ) < 2 * ((∑ d ∈ U_even, d : ℕ) : ℤ) := by rw [Nat.cast_sum]; linarith
    exact_mod_cast this
  have hev_hi : 2 * ∑ d ∈ U_even, d < 3 * n := by
    have : 2 * ((∑ d ∈ U_even, d : ℕ) : ℤ) < 3 * (n : ℤ) := by rw [Nat.cast_sum]; linarith
    exact_mod_cast this
  have hod_lo : n < 2 * ∑ d ∈ U_odd, d := by
    have : (n : ℤ) < 2 * ((∑ d ∈ U_odd, d : ℕ) : ℤ) := by rw [Nat.cast_sum]; linarith
    exact_mod_cast this
  have hod_hi : 2 * ∑ d ∈ U_odd, d < 3 * n := by
    have : 2 * ((∑ d ∈ U_odd, d : ℕ) : ℤ) < 3 * (n : ℤ) := by rw [Nat.cast_sum]; linarith
    exact_mod_cast this
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have h2dvd : 2 ^ (n.primeFactors.card - 1) ∣ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
    set S := n.primeFactors.erase 2
    have hScard : S.card = n.primeFactors.card - 1 := by
      have h1 : S.card + 1 = n.primeFactors.card := Finset.card_erase_add_one h2mem
      omega
    have hsplit : (2 ^ n.factorization 2 - 1) * ∏ p ∈ S, (p ^ n.factorization p - 1) =
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) :=
      Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p - 1) h2mem
    rw [← hsplit, ← hScard]
    refine dvd_mul_of_dvd_right ?_ _
    have h2S : ∏ _p ∈ S, (2 : ℕ) = 2 ^ S.card := by simp
    rw [← h2S]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hpne2
      · exact hodd
    have hpow_odd : (p ^ n.factorization p) % 2 = 1 := by rw [Nat.pow_mod, hpodd, one_pow]; norm_num
    have hpos : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hpp.pos
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact ⟨h2ev, h2od, hev_lo, hev_hi, hod_lo, hod_hi, h2dvd⟩
