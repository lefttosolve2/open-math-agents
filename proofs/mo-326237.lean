import OMAStatements.S_mo_326237

private lemma dvd_of_forall_emultiplicity_le {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p q : R} (hp : p ≠ 0) (hq : q ≠ 0)
    (hle : ∀ π : R, Prime π → emultiplicity π p ≤ emultiplicity π q) : p ∣ q := by
  obtain ⟨w, hw, hwp⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  have hwp_dvd : w.prod ∣ q := by
    have hle' : ∀ π : R, Prime π → emultiplicity π w.prod ≤ emultiplicity π q := fun π hπ => by
      rw [emultiplicity_eq_of_associated_right hwp]
      exact hle π hπ
    have hw0 : w.prod ≠ 0 := by
      intro h0
      rcases hwp with ⟨u, hu⟩
      rw [← hu, h0, zero_mul] at hp
      exact hp rfl
    clear hwp hp hle
    induction w using Multiset.induction generalizing q with
    | empty =>
      rw [Multiset.prod_zero]
      exact one_dvd q
    | cons r w' ih =>
      rw [Multiset.prod_cons] at hw0 hle' ⊢
      have hr : Prime r := hw r (Multiset.mem_cons_self r w')
      have hw' : ∀ b ∈ w', Prime b := fun b hb => hw b (Multiset.mem_cons_of_mem hb)
      have hw'0 : w'.prod ≠ 0 := right_ne_zero_of_mul hw0
      have hr_dvd : r ∣ q := by
        apply dvd_of_emultiplicity_pos
        have h1 : (1 : ℕ∞) ≤ emultiplicity r r := by
          have hpow : r ^ 1 ∣ r := by rw [pow_one]
          simpa only [Nat.cast_one] using
            (pow_dvd_iff_le_emultiplicity (a := r) (b := r) (k := 1)).mp hpow
        have h01 : (0 : ℕ∞) < 1 := by
          change ((0 : ℕ) : ℕ∞) < ((1 : ℕ) : ℕ∞)
          exact Nat.cast_lt.mpr Nat.zero_lt_one
        have hpos : (0 : ℕ∞) < emultiplicity r (r * w'.prod) := by
          rw [emultiplicity_mul hr]
          exact lt_of_lt_of_le h01 (le_trans h1 le_self_add)
        exact lt_of_lt_of_le hpos (hle' r hr)
      obtain ⟨q', rfl⟩ := hr_dvd
      have hq'0 : q' ≠ 0 := right_ne_zero_of_mul hq
      have hle'' : ∀ π : R, Prime π → emultiplicity π w'.prod ≤ emultiplicity π q' := by
        intro π hπ
        have hstep := hle' π hπ
        rw [emultiplicity_mul hπ, emultiplicity_mul hπ,
          (FiniteMultiplicity.of_prime_left hπ hr.ne_zero).emultiplicity_eq_multiplicity,
          (FiniteMultiplicity.of_prime_left hπ hw'0).emultiplicity_eq_multiplicity,
          (FiniteMultiplicity.of_prime_left hπ hq'0).emultiplicity_eq_multiplicity] at hstep
        rw [(FiniteMultiplicity.of_prime_left hπ hw'0).emultiplicity_eq_multiplicity,
          (FiniteMultiplicity.of_prime_left hπ hq'0).emultiplicity_eq_multiplicity]
        rw [← ENat.natCast_add, ← ENat.natCast_add, Nat.cast_le] at hstep
        rw [Nat.cast_le]
        omega
      exact mul_dvd_mul_left r (ih hq'0 hw' hle'' hw'0)
  exact hwp.symm.dvd.trans hwp_dvd

private lemma not_purely_transcendental (K : Type) [Field K] [Algebra ℚ K] (x : K)
    (hx_not : ∀ c : ℚ, algebraMap ℚ K c ≠ x)
    (hx_pow : ∀ k : ℕ, 1 ≤ k → ∃ y : K, y ^ k = x)
    (s : Set K) (hInd : AlgebraicIndependent ℚ ((↑) : s → K))
    (hTop : IntermediateField.adjoin ℚ s = ⊤) : False := by
  have hx0 : x ≠ 0 := by
    intro h
    exact hx_not 0 (by rw [map_zero, h])
  have hrep : ∀ z : K, z ≠ 0 →
      ∃ p q : MvPolynomial s ℚ, p ≠ 0 ∧ q ≠ 0 ∧
        MvPolynomial.aeval ((↑) : s → K) q ≠ 0 ∧
        z = MvPolynomial.aeval ((↑) : s → K) p / MvPolynomial.aeval ((↑) : s → K) q := by
    intro z hz0
    have hzmem : z ∈ IntermediateField.adjoin ℚ s := by rw [hTop]; trivial
    obtain ⟨r, hr, t, ht, hzt⟩ := IntermediateField.mem_adjoin_iff_div.mp hzmem
    have hr' : r ∈ Algebra.adjoin ℚ (Set.range ((↑) : s → K)) := by rwa [Subtype.range_coe]
    have ht' : t ∈ Algebra.adjoin ℚ (Set.range ((↑) : s → K)) := by rwa [Subtype.range_coe]
    let p : MvPolynomial s ℚ := hInd.repr ⟨r, hr'⟩
    let q : MvPolynomial s ℚ := hInd.repr ⟨t, ht'⟩
    have hp_eq : MvPolynomial.aeval ((↑) : s → K) p = r := hInd.aeval_repr ⟨r, hr'⟩
    have hq_eq : MvPolynomial.aeval ((↑) : s → K) q = t := hInd.aeval_repr ⟨t, ht'⟩
    have hr0 : r ≠ 0 := fun h => hz0 (by rw [hzt, h, zero_div])
    have ht0 : t ≠ 0 := fun h => hz0 (by rw [hzt, h, div_zero])
    have hp0 : p ≠ 0 := fun h => hr0 (by rw [← hp_eq, h, map_zero])
    have hq0 : q ≠ 0 := fun h => ht0 (by rw [← hq_eq, h, map_zero])
    exact ⟨p, q, hp0, hq0, by rwa [hq_eq], by rw [hp_eq, hq_eq, hzt]⟩
  obtain ⟨p, q, hp0, hq0, hq_ev, hx_eq⟩ := hrep x hx0
  have hne_C : ∀ c : ℚ, p ≠ MvPolynomial.C c * q := by
    intro c hc
    have hev : MvPolynomial.aeval ((↑) : s → K) p =
        algebraMap ℚ K c * MvPolynomial.aeval ((↑) : s → K) q := by
      rw [hc, map_mul, MvPolynomial.aeval_C]
    apply hx_not c
    rw [hx_eq, hev, mul_div_cancel_right₀ _ hq_ev]
  have hex_prime : ∃ π : MvPolynomial s ℚ, Prime π ∧ emultiplicity π p ≠ emultiplicity π q := by
    by_contra hall
    push Not at hall
    have hpq : p ∣ q := dvd_of_forall_emultiplicity_le hp0 hq0 fun π hπ => (hall π hπ).le
    have hqp : q ∣ p := dvd_of_forall_emultiplicity_le hq0 hp0 fun π hπ => (hall π hπ).ge
    rcases associated_of_dvd_dvd hqp hpq with ⟨u, hu⟩
    obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    exact hne_C c (by rw [← hu, hc, mul_comm])
  obtain ⟨π, hπ, hπ_ne⟩ := hex_prime
  have hfm_p := FiniteMultiplicity.of_prime_left hπ hp0
  have hfm_q := FiniteMultiplicity.of_prime_left hπ hq0
  let m : ℕ := multiplicity π p
  let n : ℕ := multiplicity π q
  have hmn : m ≠ n := by
    intro heq
    apply hπ_ne
    rw [hfm_p.emultiplicity_eq_multiplicity, hfm_q.emultiplicity_eq_multiplicity]
    exact congr_arg Nat.cast heq
  let k : ℕ := m + n + 1
  obtain ⟨y, hyk⟩ := hx_pow k (by omega)
  have hy0 : y ≠ 0 := fun h => hx0 (by rw [← hyk, h, zero_pow (by omega)])
  obtain ⟨a, b, ha0, hb0, hb_ev, hy_eq⟩ := hrep y hy0
  have hpoly : p * b ^ k = q * a ^ k := by
    have hdiv : (MvPolynomial.aeval ((↑) : s → K) a) ^ k /
        (MvPolynomial.aeval ((↑) : s → K) b) ^ k =
        MvPolynomial.aeval ((↑) : s → K) p / MvPolynomial.aeval ((↑) : s → K) q := by
      rw [← div_pow, ← hy_eq, hyk, hx_eq]
    rw [div_eq_div_iff (pow_ne_zero k hb_ev) hq_ev] at hdiv
    have hmul : MvPolynomial.aeval ((↑) : s → K) (p * b ^ k) =
        MvPolynomial.aeval ((↑) : s → K) (q * a ^ k) := by
      simp only [map_mul, map_pow]
      rw [← hdiv, mul_comm]
    exact algebraicIndependent_iff_injective_aeval.mp hInd hmul
  have hmult := congr_arg (emultiplicity π) hpoly
  rw [emultiplicity_mul hπ, emultiplicity_mul hπ, emultiplicity_pow hπ, emultiplicity_pow hπ,
    hfm_p.emultiplicity_eq_multiplicity, hfm_q.emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hπ hb0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hπ ha0).emultiplicity_eq_multiplicity] at hmult
  have hnat : m + (m + n + 1) * multiplicity π b = n + (m + n + 1) * multiplicity π a := by
    dsimp only [m, n, k] at hmult ⊢
    rw [← ENat.natCast_mul, ← ENat.natCast_add, ← ENat.natCast_mul, ← ENat.natCast_add,
      ENat.natCast_inj] at hmult
    exact hmult
  rcases lt_trichotomy (multiplicity π b) (multiplicity π a) with hlt | heq | hgt
  · have hstep : multiplicity π b + 1 ≤ multiplicity π a := hlt
    nlinarith
  · rw [heq] at hnat
    exact hmn (by omega)
  · have hstep : multiplicity π a + 1 ≤ multiplicity π b := hgt
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326237.main) := by
  intro hmain
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let x : (U : Filter ℕ).Germ ℚ := (fun n : ℕ => (2 : ℚ) ^ n.factorial)
  have hx_not : ∀ c : ℚ, OMA.S_mo_326237.diag ℚ U c ≠ x := by
    intro c hc
    change ((fun _ : ℕ => c) : (U : Filter ℕ).Germ ℚ) =
      ((fun n : ℕ => (2 : ℚ) ^ n.factorial) : (U : Filter ℕ).Germ ℚ) at hc
    have hev : ∀ᶠ n : ℕ in (U : Filter ℕ), c = (2 : ℚ) ^ n.factorial := Filter.Germ.coe_eq.mp hc
    obtain ⟨N, hN⟩ := exists_nat_gt c
    have hlt : ∀ᶠ n : ℕ in (U : Filter ℕ), c < (2 : ℚ) ^ n.factorial :=
      ((Filter.eventually_ge_atTop N).mono fun n hn => by
        have hnat : N < 2 ^ n.factorial :=
          lt_of_le_of_lt hn (lt_of_le_of_lt (Nat.self_le_factorial n) Nat.lt_two_pow_self)
        have hq : (N : ℚ) < (2 : ℚ) ^ n.factorial := by exact_mod_cast hnat
        exact lt_trans hN hq).filter_mono Nat.hyperfilter_le_atTop
    obtain ⟨n, h1, h2⟩ := (hev.and hlt).exists
    linarith
  have hx_pow : ∀ k : ℕ, 1 ≤ k → ∃ y : (U : Filter ℕ).Germ ℚ, y ^ k = x := by
    intro k hk
    refine ⟨(fun n : ℕ => (2 : ℚ) ^ (n.factorial / k)), ?_⟩
    dsimp only [x]
    rw [← Filter.Germ.coe_pow, Filter.Germ.coe_eq]
    exact ((Filter.eventually_ge_atTop k).mono fun n hn => by
      change ((2 : ℚ) ^ (n.factorial / k)) ^ k = (2 : ℚ) ^ n.factorial
      rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_factorial (by omega) hn)]).filter_mono
      Nat.hyperfilter_le_atTop
  obtain ⟨s, hInd, hTop⟩ := hmain ℚ ℕ U
  exact @not_purely_transcendental ((U : Filter ℕ).Germ ℚ) inferInstance
    (OMA.S_mo_326237.diag ℚ U).toAlgebra x hx_not hx_pow s hInd hTop
