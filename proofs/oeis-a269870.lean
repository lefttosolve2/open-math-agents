import OMAStatements.S_oeis_a269870

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a269870

private lemma ordinary_subset_oddOnly (N : ℕ) : ordinary N ⊆ oddOnly N := by
  intro n hn
  simp only [ordinary, oddOnly, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
  refine ⟨hn.1, ?_⟩
  have hpos : 0 < n := hn.1.1
  -- Write n = 2^a * m with m odd; then (oddDivisors n).card = m.divisors.card ∣ n.divisors.card
  let a := n.factorization 2
  let m := n / 2 ^ a
  have hdvd2 : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ a * m = n := Nat.mul_div_cancel' hdvd2
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hmul
    omega
  have hm_odd : ¬ 2 ∣ m := by
    intro h2
    have hpow : 2 ^ (a + 1) ∣ n := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) h2
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne').mp hpow
    omega
  have hcop : Nat.Coprime (2 ^ a) m := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd
  have hcard_mul : n.divisors.card = (2 ^ a).divisors.card * m.divisors.card := by
    rw [← hmul]
    exact hcop.card_divisors_mul
  have hodd_eq : oddDivisors n = m.divisors := by
    ext d
    simp only [oddDivisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdodd⟩
      refine ⟨?_, hm_ne⟩
      have hcopd : Nat.Coprime d (2 ^ a) := by
        apply Nat.Coprime.pow_right
        apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
        omega
      rw [← hmul] at hdn
      exact hcopd.dvd_of_dvd_mul_left hdn
    · rintro ⟨hdm, _⟩
      refine ⟨⟨dvd_trans hdm ⟨2 ^ a, by rw [mul_comm, hmul]⟩, hpos.ne'⟩, ?_⟩
      by_contra h
      have h2d : 2 ∣ d := by omega
      exact hm_odd (dvd_trans h2d hdm)
  rw [hodd_eq]
  have hdvd_card : m.divisors.card ∣ n.divisors.card := ⟨(2 ^ a).divisors.card, by rw [hcard_mul, mul_comm]⟩
  exact hn.2.coprime_dvd_right hdvd_card

private lemma isSquare_of_odd_divisors_card {m : ℕ} (hm : m ≠ 0) (hodd : Odd m.divisors.card) :
    IsSquare m := by
  by_contra hnsq
  have heven : Even m.divisors.card := by
    -- Pair d with m / d on m.divisors; no fixed point since m is not a square
    let f : ℕ → ℕ := fun d => m / d
    have hinv : ∀ d ∈ m.divisors, f (f d) = d := by
      intro d hd
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm)
      exact Nat.div_div_self hdm hm
    have hmem : ∀ d ∈ m.divisors, f d ∈ m.divisors := by
      intro d hd
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdm, hm⟩
    have hne : ∀ d ∈ m.divisors, f d ≠ d := by
      intro d hd heq
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      have : d * d = m := by
        calc d * d = d * (m / d) := by congr 1; exact heq.symm
        _ = m := Nat.mul_div_cancel' hdm
      exact hnsq ⟨d, this.symm⟩
    have hlt := Finset.card_filter_add_card_filter_not (s := m.divisors) (p := fun d => d < f d)
    have hbij : (m.divisors.filter (fun d => d < f d)).card =
        (m.divisors.filter (fun d => ¬ d < f d)).card := by
      refine Finset.card_bij (fun d _ => f d) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        refine ⟨hmem d hd.1, ?_⟩
        rw [hinv d hd.1]
        omega
      · intro d1 hd1 d2 hd2 heq
        simp only [Finset.mem_filter] at hd1 hd2
        have := congrArg f heq
        rwa [hinv d1 hd1.1, hinv d2 hd2.1] at this
      · intro d hd
        simp only [Finset.mem_filter] at hd
        refine ⟨f d, ?_, hinv d hd.1⟩
        simp only [Finset.mem_filter]
        refine ⟨hmem d hd.1, ?_⟩
        rw [hinv d hd.1]
        have hneq := hne d hd.1
        omega
    rw [← hbij] at hlt
    exact ⟨(m.divisors.filter (fun d => d < f d)).card, by omega⟩
  exact Nat.not_even_iff_odd.mpr hodd heven

private lemma sdiff_subset_sq_or_two_sq (N : ℕ) :
    oddOnly N \ ordinary N ⊆
      ((Finset.range (Nat.sqrt N + 1)).image (fun k => k * k)) ∪
      ((Finset.range (Nat.sqrt N + 1)).image (fun k => 2 * (k * k))) := by
  intro n hn
  simp only [Finset.mem_sdiff, oddOnly, ordinary, Finset.mem_filter, Finset.mem_Ioc] at hn
  have hpos : 0 < n := hn.1.1.1
  have hleN : n ≤ N := hn.1.1.2
  have hcop_odd : n.Coprime (oddDivisors n).card := hn.1.2
  have hnot_cop : ¬ n.Coprime n.divisors.card := fun hc => hn.2 ⟨hn.1.1, hc⟩
  -- n must be even; otherwise oddDivisors n = n.divisors
  have heven_n : 2 ∣ n := by
    by_contra hodd_n
    have heq : oddDivisors n = n.divisors := by
      ext d
      simp only [oddDivisors, Finset.mem_filter, and_iff_left_iff_imp]
      intro hd
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      by_contra h2
      exact hodd_n (dvd_trans (by omega : 2 ∣ d) hdn)
    rw [heq] at hcop_odd
    exact hnot_cop hcop_odd
  -- Write n = 2^a * m with m odd
  let a := n.factorization 2
  let m := n / 2 ^ a
  have hdvd2 : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ a * m = n := Nat.mul_div_cancel' hdvd2
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hmul
    omega
  have hm_odd : ¬ 2 ∣ m := by
    intro h2
    have hpow : 2 ^ (a + 1) ∣ n := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) h2
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos.ne').mp hpow
    omega
  have hodd_eq : oddDivisors n = m.divisors := by
    ext d
    simp only [oddDivisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdodd⟩
      refine ⟨?_, hm_ne⟩
      have hcopd : Nat.Coprime d (2 ^ a) := by
        apply Nat.Coprime.pow_right
        apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
        omega
      rw [← hmul] at hdn
      exact hcopd.dvd_of_dvd_mul_left hdn
    · rintro ⟨hdm, _⟩
      refine ⟨⟨dvd_trans hdm ⟨2 ^ a, by rw [mul_comm, hmul]⟩, hpos.ne'⟩, ?_⟩
      by_contra h
      exact hm_odd (dvd_trans (by omega : 2 ∣ d) hdm)
  rw [hodd_eq] at hcop_odd
  have hnot2 : ¬ 2 ∣ m.divisors.card := by
    intro h2
    have := Nat.dvd_gcd heven_n h2
    rw [hcop_odd.gcd_eq_one] at this
    omega
  have hodd_card : Odd m.divisors.card := Nat.odd_iff.mpr (by omega)
  obtain ⟨r, hr⟩ := isSquare_of_odd_divisors_card hm_ne hodd_card
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · left
    refine ⟨2 ^ b * r, ?_, ?_⟩
    · have hsq : (2 ^ b * r) * (2 ^ b * r) = n := by
        calc (2 ^ b * r) * (2 ^ b * r) = (2 ^ b * 2 ^ b) * (r * r) := by ring
        _ = 2 ^ (b + b) * m := by rw [← pow_add, ← hr]
        _ = n := by rw [← hb, hmul]
      have hle : (2 ^ b * r) * (2 ^ b * r) ≤ N := by omega
      have := Nat.le_sqrt.mpr hle
      omega
    · calc (2 ^ b * r) * (2 ^ b * r) = (2 ^ b * 2 ^ b) * (r * r) := by ring
      _ = 2 ^ (b + b) * m := by rw [← pow_add, ← hr]
      _ = n := by rw [← hb, hmul]
  · right
    refine ⟨2 ^ b * r, ?_, ?_⟩
    · have hsq : 2 * ((2 ^ b * r) * (2 ^ b * r)) = n := by
        calc 2 * ((2 ^ b * r) * (2 ^ b * r)) = (2 ^ (2 * b + 1)) * (r * r) := by ring
        _ = 2 ^ a * m := by rw [← hb, ← hr]
        _ = n := hmul
      have hle : (2 ^ b * r) * (2 ^ b * r) ≤ N := by omega
      have := Nat.le_sqrt.mpr hle
      omega
    · calc 2 * ((2 ^ b * r) * (2 ^ b * r)) = (2 ^ (2 * b + 1)) * (r * r) := by ring
      _ = 2 ^ a * m := by rw [← hb, ← hr]
      _ = n := hmul

private lemma card_diff_bound (N : ℕ) :
    (oddOnly N).card - (ordinary N).card ≤ 2 * (Nat.sqrt N + 1) := by
  have hsub := ordinary_subset_oddOnly N
  rw [← Finset.card_sdiff_of_subset hsub]
  calc (oddOnly N \ ordinary N).card
      ≤ (((Finset.range (Nat.sqrt N + 1)).image (fun k => k * k)) ∪
         ((Finset.range (Nat.sqrt N + 1)).image (fun k => 2 * (k * k)))).card :=
        Finset.card_le_card (sdiff_subset_sq_or_two_sq N)
    _ ≤ ((Finset.range (Nat.sqrt N + 1)).image (fun k => k * k)).card +
        ((Finset.range (Nat.sqrt N + 1)).image (fun k => 2 * (k * k))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.range (Nat.sqrt N + 1)).card + (Finset.range (Nat.sqrt N + 1)).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (Nat.sqrt N + 1) := by simp [two_mul]

end OMA.S_oeis_a269870

theorem OMA.solution : type_of% @OMA.S_oeis_a269870.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  refine ⟨max 1 (M * M + 1), fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast (by omega : 0 < N)
  have hsub := OMA.S_oeis_a269870.ordinary_subset_oddOnly N
  have hle_card : (OMA.S_oeis_a269870.ordinary N).card ≤ (OMA.S_oeis_a269870.oddOnly N).card :=
    Finset.card_le_card hsub
  have hnn : (0 : ℝ) ≤ (((OMA.S_oeis_a269870.oddOnly N).card -
      (OMA.S_oeis_a269870.ordinary N).card : ℕ) : ℝ) / (N : ℝ) := by positivity
  have heq_sub : ((OMA.S_oeis_a269870.oddOnly N).card : ℝ) - ((OMA.S_oeis_a269870.ordinary N).card : ℝ) =
      (((OMA.S_oeis_a269870.oddOnly N).card - (OMA.S_oeis_a269870.ordinary N).card : ℕ) : ℝ) := by
    exact (Nat.cast_sub hle_card).symm
  rw [heq_sub, abs_of_nonneg hnn]
  have hbd_nat := OMA.S_oeis_a269870.card_diff_bound N
  have hbd : ((((OMA.S_oeis_a269870.oddOnly N).card -
      (OMA.S_oeis_a269870.ordinary N).card : ℕ) : ℝ)) ≤ 2 * ((Nat.sqrt N : ℝ) + 1) := by
    exact_mod_cast hbd_nat
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    have : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    exact_mod_cast this
  have hN_ge : (M : ℝ) ^ 2 < (N : ℝ) := by
    have : M * M + 1 ≤ N := le_trans (le_max_right _ _) hN
    have h1 : (M * M : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : M * M < N)
    nlinarith
  have hsqrt_gt : (M : ℝ) < Real.sqrt (N : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    exact hN_ge
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : 1 ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast this
  have hnum : 2 * ((Nat.sqrt N : ℝ) + 1) ≤ 4 * Real.sqrt (N : ℝ) := by linarith
  have hdiv : 4 * Real.sqrt (N : ℝ) / (N : ℝ) = 4 / Real.sqrt (N : ℝ) := by
    have hspos : 0 < Real.sqrt (N : ℝ) := by linarith
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by positivity)
    field_simp
    linarith
  calc (((OMA.S_oeis_a269870.oddOnly N).card -
        (OMA.S_oeis_a269870.ordinary N).card : ℕ) : ℝ) / (N : ℝ)
      ≤ (2 * ((Nat.sqrt N : ℝ) + 1)) / (N : ℝ) := by gcongr
    _ ≤ (4 * Real.sqrt (N : ℝ)) / (N : ℝ) := by gcongr
    _ = 4 / Real.sqrt (N : ℝ) := hdiv
    _ < ε := by
        rw [div_lt_iff₀ (by linarith : 0 < Real.sqrt (N : ℝ))]
        have h4 : 4 < (M : ℝ) * ε := by
          have := (div_lt_iff₀ hε).mp hM
          linarith
        nlinarith
