import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1

theorem L1 : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (P : Ideal (NumberField.RingOfIntegers K)), P ≠ ⊥ → P.IsPrime → ∃ p : ℕ, p.Prime ∧ (p : NumberField.RingOfIntegers K) ∈ P ∧ (Ideal.absNorm P = p ∨ Ideal.absNorm P = p ^ 2) ∧ ∀ q : ℕ, q.Prime → (q : NumberField.RingOfIntegers K) ∈ P → q = p := by
  classical
  intro K _ _ hK P hP hprime
  let R := NumberField.RingOfIntegers K
  letI : P.IsPrime := hprime
  have hc : Nat.card (R ⧸ P) = Ideal.absNorm P := by
    first
    | rfl
    | exact (Ideal.absNorm_apply P).symm
    | symm
      exact?
  have hn0 : Ideal.absNorm P ≠ 0 := by
    first
    | exact fun h => hP (Ideal.absNorm_eq_zero_iff.mp h)
    | exact (Ideal.absNorm_pos_of_ne_bot hP).ne'
    | exact (Ideal.absNorm_pos_iff.mpr hP).ne'
    | simpa using hP
    | intro h
      apply hP
      exact?
    | haveI : Finite (R ⧸ P) := by
        first
        | exact Ring.HasFiniteQuotients.finiteQuotient P hP
        | exact Finite.of_fintype (Ideal.Quotient.fintype P hP)
        | exact?
      rw [← hc]
      exact Nat.card_pos.ne'
  haveI : Finite (R ⧸ P) := by
    have h : Nat.card (R ⧸ P) ≠ 0 := by simpa only [hc] using hn0
    first
    | exact Nat.finite_of_card_ne_zero h
    | exact?
  have hn1 : Ideal.absNorm P ≠ 1 := by
    first
    | exact fun h => hprime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    | simpa using hprime.ne_top
    | intro h
      apply hprime.ne_top
      exact?
    | haveI : Nontrivial (R ⧸ P) := by
        first
        | infer_instance
        | exact Ideal.Quotient.nontrivial hprime.ne_top
        | exact?
      have h : 1 < Nat.card (R ⧸ P) := by
        first
        | exact Finite.one_lt_card
        | exact Nat.one_lt_card
        | letI := Fintype.ofFinite (R ⧸ P)
          rw [Nat.card_eq_fintype_card]
          exact Fintype.one_lt_card
        | exact?
      exact (hc ▸ h).ne'
  have hmem : (Ideal.absNorm P : R) ∈ P := by
    first
    | exact Ideal.absNorm_mem P
    | letI := Fintype.ofFinite (R ⧸ P)
      have hz : Nat.card (R ⧸ P) • (1 : R ⧸ P) = 0 := by
        first
        | exact nsmul_natCard_eq_zero _
        | rw [Nat.card_eq_fintype_card]
          first
          | exact nsmul_card_eq_zero _
          | exact?
      have hz' : Ideal.Quotient.mk P (Ideal.absNorm P : R) = 0 := by
        rw [map_natCast, ← hc]
        simpa only [nsmul_eq_mul, mul_one] using hz
      first
      | exact Ideal.Quotient.eq_zero_iff_mem.mp hz'
      | exact (Ideal.Quotient.eq_zero_iff_mem P).mp hz'
      | exact?
  have hex (n : ℕ) : n ≠ 0 → (n : R) ∈ P →
      ∃ p : ℕ, p.Prime ∧ (p : R) ∈ P := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hnP
      have hn' : n ≠ 1 := by
        rintro rfl
        have h1 : (1 : R) ∈ P := by simpa using hnP
        apply hprime.ne_top
        apply top_unique
        intro x _
        simpa only [mul_one] using P.mul_mem_left x h1
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn'
      obtain ⟨m, hm⟩ : p ∣ n := Nat.minFac_dvd n
      have hmul : (p : R) * (m : R) ∈ P := by
        rw [← Nat.cast_mul, ← hm]
        exact hnP
      rcases hprime.mem_or_mem hmul with hpP | hmP
      · exact ⟨p, hp, hpP⟩
      · have hm0 : m ≠ 0 := by
          intro he
          apply hn
          simp [hm, he]
        have hmn : m < n := by
          calc
            m = 1 * m := (one_mul m).symm
            _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm0)
            _ = n := hm.symm
        exact ih m hmn hm0 hmP
  obtain ⟨p, hp, hpP⟩ := hex _ hn0 hmem
  have hrank : Module.finrank ℤ R = 2 := by
    have h : Module.finrank ℤ R = Module.finrank ℚ K := by
      first
      | exact NumberField.RingOfIntegers.rank K
      | exact NumberField.RingOfIntegers.finrank K
      | simpa using (Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis K))
      | exact?
    exact h.trans hK
  have hdiv (r : ℕ) (hrP : (r : R) ∈ P) : Ideal.absNorm P ∣ r ^ 2 := by
    have hle : Ideal.span ({(r : R)} : Set R) ≤ P :=
      Ideal.span_le.mpr (by simpa using hrP)
    have hnorm : Ideal.absNorm (Ideal.span ({(r : R)} : Set R)) = r ^ 2 := by
      calc
        _ = (Algebra.norm ℤ (r : R)).natAbs := by
          first
          | exact Ideal.absNorm_span_singleton _
          | exact?
        _ = r ^ 2 := by
          rw [show (r : R) = algebraMap ℤ R (r : ℤ) by simp,
            Algebra.norm_algebraMap, hrank]
          simp [Int.natAbs_pow]
    rw [← hnorm]
    first
    | exact Ideal.absNorm_dvd_absNorm_of_le hle
    | exact?
  have he : ∃ i : ℕ, i ≤ 2 ∧ Ideal.absNorm P = p ^ i := by
    have hd := hdiv p hpP
    first
    | exact (Nat.dvd_prime_pow hp).mp hd
    | exact (Nat.dvd_prime_pow hp 2).mp hd
    | obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨i, hi, he.symm⟩
    | exact?
  obtain ⟨i, hi, hei⟩ := he
  have hic : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hnorm : Ideal.absNorm P = p ∨ Ideal.absNorm P = p ^ 2 := by
    rcases hic with rfl | rfl | rfl
    · exact (hn1 (by simpa using hei)).elim
    · exact Or.inl (by simpa using hei)
    · exact Or.inr hei
  refine ⟨p, hp, hpP, hnorm, ?_⟩
  intro q hq hqP
  have hpd : p ∣ Ideal.absNorm P := by
    rcases hnorm with h | h
    · rw [h]
    · rw [h, pow_two]
      exact ⟨p, rfl⟩
  have hpq : p ∣ q * q := by
    simpa only [pow_two] using dvd_trans hpd (hdiv q hqP)
  have hpq' : p ∣ q := (hp.dvd_mul.mp hpq).elim id id
  exact (((Nat.dvd_prime hq).mp hpq').resolve_left hp.ne_one).symm

theorem L2 : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ p : ℕ, p.Prime → ∃ c : Ideal (NumberField.RingOfIntegers K) → Bool, Set.InjOn c {P : Ideal (NumberField.RingOfIntegers K) | P ≠ ⊥ ∧ P.IsPrime ∧ (p : NumberField.RingOfIntegers K) ∈ P} := by
  classical
  intro K _ _ hK p hp
  let R := NumberField.RingOfIntegers K
  let S : Set (Ideal R) := {I | I ≠ ⊥ ∧ I.IsPrime ∧ (p : R) ∈ I}
  change ∃ c : Ideal R → Bool, Set.InjOn c S
  have maximal {I : Ideal R} (hI : I ∈ S) : I.IsMaximal := by
    change I ≠ ⊥ ∧ I.IsPrime ∧ (p : R) ∈ I at hI
    obtain ⟨hne, hprime, _⟩ := hI
    letI : I.IsPrime := hprime
    first
    | exact hprime.isMaximal hne
    | exact Ideal.IsPrime.isMaximal hne
    | exact Ring.DimensionLEOne.maximalOfPrime hne hprime
    | exact?
  have eq_of_max {I J : Ideal R} (hI : I.IsMaximal) (hJ : J ≠ ⊤)
      (hIJ : I ≤ J) : I = J := by
    letI : I.IsMaximal := hI
    first
    | exact hI.eq_of_le hJ hIJ
    | exact (hI.eq_of_le hJ hIJ).symm
    | have hc : IsCoatom I := by
        first
        | exact hI.isCoatom
        | exact Ideal.isMaximal_iff.mp hI
        | exact?
      by_contra hn
      exact hJ (hc.2 _ (lt_of_le_of_ne hIJ hn))
    | exact?
  have comax {I J : Ideal R} (hI : I ∈ S) (hJ : J ∈ S) (hne : I ≠ J) :
      I ⊔ J = ⊤ := by
    by_contra hn
    have hi := eq_of_max (maximal hI) hn (le_sup_left : I ≤ I ⊔ J)
    have hj := eq_of_max (maximal hJ) hn (le_sup_right : J ≤ I ⊔ J)
    exact hne (hi.trans hj.symm)
  have split_one {I J : Ideal R} (h : I ⊔ J = ⊤) :
      ∃ a ∈ I, ∃ b ∈ J, a + b = (1 : R) := by
    have hm : (1 : R) ∈ I ⊔ J := by simp [h]
    first
    | exact Submodule.mem_sup.mp hm
    | exact Ideal.mem_sup.mp hm
    | exact?
  have mem_prod {I J : Ideal R} {x a b : R} (hxI : x ∈ I) (hxJ : x ∈ J)
      (ha : a ∈ I) (hb : b ∈ J) (hab : a + b = 1) : x ∈ I * J := by
    have hax : a * x ∈ I * J := Ideal.mul_mem_mul ha hxJ
    have hbx : b * x ∈ I * J := by
      rw [mul_comm b x]
      exact Ideal.mul_mem_mul hxI hb
    rw [← one_mul x, ← hab, add_mul]
    exact (I * J).add_mem hax hbx
  have norm_ge {I : Ideal R} (hI : I ∈ S) : p ≤ Ideal.absNorm I := by
    change I ≠ ⊥ ∧ I.IsPrime ∧ (p : R) ∈ I at hI
    obtain ⟨q, _, _, hnorm, huniq⟩ := L1 K hK I hI.1 hI.2.1
    have he : p = q := huniq p hp hI.2.2
    subst q
    rcases hnorm with h | h
    · exact h.ge
    · rw [h, pow_two]
      simpa only [mul_one] using (Nat.mul_le_mul_left p hp.one_lt.le)
  have hrank : Module.finrank ℤ R = 2 := by
    suffices h : Module.finrank ℤ R = Module.finrank ℚ K from h.trans hK
    change Module.finrank ℤ (NumberField.RingOfIntegers K) = Module.finrank ℚ K
    first
    | exact NumberField.RingOfIntegers.finrank K
    | exact NumberField.RingOfIntegers.finrank
    | exact NumberField.RingOfIntegers.rank K
    | simpa using (NumberField.integralBasis K).card_eq_finrank.symm
    | exact IsFractionRing.finrank_eq ℤ ℚ (NumberField.RingOfIntegers K) K
    | exact?
  have norm_p : Ideal.absNorm (Ideal.span ({(p : R)} : Set R)) = p ^ 2 := by
    have hc : (p : R) = algebraMap ℤ R (p : ℤ) := by simp
    rw [hc, Ideal.absNorm_span_singleton, Algebra.norm_algebraMap, hrank] <;>
      simp [pow_two, Int.natAbs_mul]
  have norm_mul (I J : Ideal R) :
      Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J := by
    first
    | exact map_mul Ideal.absNorm I J
    | exact Ideal.absNorm_mul I J
    | exact?
  have no_three {I J T : Ideal R} (hI : I ∈ S) (hJ : J ∈ S) (hT : T ∈ S)
      (hIJ : I ≠ J) (hIT : I ≠ T) (hJT : J ≠ T) : False := by
    have hpI : (p : R) ∈ I := hI.2.2
    have hpJ : (p : R) ∈ J := hJ.2.2
    have hpT : (p : R) ∈ T := hT.2.2
    obtain ⟨u, hu, v, hv, huv⟩ := split_one (comax hI hJ hIJ)
    have hpIJ : (p : R) ∈ I * J := mem_prod hpI hpJ hu hv huv
    obtain ⟨a, ha, b, hb, hab⟩ := split_one (comax hI hT hIT)
    obtain ⟨c, hc, d, hd, hcd⟩ := split_one (comax hJ hT hJT)
    have hone : a * c + (b + a * d) = 1 := by
      calc
        a * c + (b + a * d) = a * (c + d) + b := by ring
        _ = 1 := by rw [hcd, mul_one, hab]
    have hpProd : (p : R) ∈ (I * J) * T :=
      mem_prod hpIJ hpT (Ideal.mul_mem_mul ha hc)
        (T.add_mem hb (T.mul_mem_left a hd)) hone
    have hle : Ideal.span ({(p : R)} : Set R) ≤ (I * J) * T := by
      first
      | exact Ideal.span_singleton_le_iff_mem.mpr hpProd
      | exact Ideal.span_le.mpr (by simpa using hpProd)
    have hdvd : Ideal.absNorm ((I * J) * T) ∣
        Ideal.absNorm (Ideal.span ({(p : R)} : Set R)) := by
      first
      | exact Ideal.absNorm_dvd_absNorm_of_le hle
      | exact Ideal.absNorm_dvd_of_le hle
      | exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)
      | exact?
    rw [norm_p] at hdvd
    have hlo : p ^ 3 ≤ Ideal.absNorm ((I * J) * T) := by
      rw [norm_mul, norm_mul I J, pow_succ p 2, pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul (norm_ge hI) (norm_ge hJ)) (norm_ge hT)
    have hup : Ideal.absNorm ((I * J) * T) ≤ p ^ 2 :=
      Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ 2 < p ^ 3 := by
      calc
        p ^ 2 = p ^ 2 * 1 := (mul_one _).symm
        _ < p ^ 2 * p := mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
        _ = p ^ 3 := (pow_succ p 2).symm
    exact (not_lt_of_ge (hlo.trans hup)) hlt
  by_cases hpair : ∃ I ∈ S, ∃ J ∈ S, I ≠ J
  · obtain ⟨I, hI, J, hJ, hIJ⟩ := hpair
    have hall {T : Ideal R} (hT : T ∈ S) : T = I ∨ T = J := by
      by_cases hi : T = I
      · exact Or.inl hi
      by_cases hj : T = J
      · exact Or.inr hj
      have hIT : I ≠ T := fun h => hi (Eq.symm h)
      have hJT : J ≠ T := fun h => hj (Eq.symm h)
      exact (no_three hI hJ hT hIJ hIT hJT).elim
    have hJI : J ≠ I := hIJ.symm
    refine ⟨fun T => if T = I then true else false, ?_⟩
    intro A hA B hB he
    change (if A = I then true else false) = (if B = I then true else false) at he
    rcases hall hA with hAI | hAJ <;> rcases hall hB with hBI | hBJ
    · exact hAI.trans hBI.symm
    · simp [hAI, hBJ, hJI] at he
    · simp [hAJ, hBI, hJI] at he
    · exact hAJ.trans hBJ.symm
  · refine ⟨fun _ => false, ?_⟩
    intro A hA B hB _
    by_contra hn
    exact hpair ⟨A, hA, B, hB, hn⟩

theorem L3 : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∃ f : {I : Ideal (NumberField.RingOfIntegers K) // I ≠ ⊥} → ℕ × ℕ, Function.Injective f ∧ ∀ I : {I : Ideal (NumberField.RingOfIntegers K) // I ≠ ⊥}, (f I).1 * (f I).2 = Ideal.absNorm I.val := by
  classical
  intro K _ _ hK
  let R := NumberField.RingOfIntegers K
  let A := Ideal R
  let Good (P : A) : Prop := P ≠ ⊥ ∧ P.IsPrime
  have hex : ∀ P : A, ∃ p : ℕ, Good P →
      p.Prime ∧ (p : R) ∈ P ∧ (Ideal.absNorm P = p ∨ Ideal.absNorm P = p ^ 2) := by
    intro P
    by_cases h : Good P
    · obtain ⟨p, hp, hm, hn, _⟩ := L1 K hK P h.1 h.2
      exact ⟨p, fun _ => ⟨hp, hm, hn⟩⟩
    · exact ⟨2, fun h' => (h h').elim⟩
  choose p hp using hex
  have hcolors : ∀ q : ℕ, ∃ c : A → Bool, q.Prime →
      Set.InjOn c {P : A | P ≠ ⊥ ∧ P.IsPrime ∧ (q : R) ∈ P} := by
    intro q
    by_cases hq : q.Prime
    · obtain ⟨c, hc⟩ := L2 K hK q hq
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => false, fun h => (hq h).elim⟩
  choose c hc using hcolors
  let col (P : A) : Bool := c (p P) P
  let e (P : A) : ℕ := if Ideal.absNorm P = p P then 1 else 2
  have en (P : A) (hP : Good P) : Ideal.absNorm P = p P ^ e P := by
    by_cases h : Ideal.absNorm P = p P
    · simpa only [e, if_pos h, pow_one] using h
    · simpa only [e, if_neg h] using ((hp P hP).2.2.resolve_left h)
  have same (P Q : A) (hP : Good P) (hQ : Good Q)
      (h : p Q = p P) (hb : col Q = col P) : Q = P := by
    have hm : (p P : R) ∈ Q := by
      simpa only [h] using (hp Q hQ).2.1
    exact hc (p P) (hp P hP).1 ⟨hQ.1, hQ.2, hm⟩
      ⟨hP.1, hP.2, (hp P hP).2.1⟩ (by simpa only [col, h] using hb)
  let w (b : Bool) (P : A) : ℕ := if col P = b then Ideal.absNorm P else 1
  let N (b : Bool) (s : Multiset A) : ℕ := (s.map (w b)).prod
  have wne (b : Bool) (Q : A) (hQ : Good Q) : w b Q ≠ 0 := by
    by_cases hb : col Q = b
    · simpa only [w, if_pos hb, en Q hQ] using
        (pow_ne_zero (e Q) (hp Q hQ).1.ne_zero)
    · simp [w, hb]
  have valpow (q r : ℕ) (hr : r.Prime) (n : ℕ) :
      (r ^ n).factorization q = if r = q then n else 0 := by
    have hr' : r.factorization = Finsupp.single r 1 := by
      first
      | exact hr.factorization
      | exact Nat.factorization_prime hr
      | exact?
    rw [Nat.factorization_pow, hr']
    by_cases h : r = q
    · subst q
      simp [Finsupp.smul_apply, smul_eq_mul]
    · simp [Finsupp.smul_apply, Finsupp.single_apply, h, Ne.symm h]
  have wval (P Q : A) (hP : Good P) (hQ : Good Q) :
      (w (col P) Q).factorization (p P) = if Q = P then e P else 0 := by
    by_cases h : Q = P
    · subst Q
      simpa only [w, if_pos rfl, en P hP] using
        valpow (p P) (p P) (hp P hP).1 (e P)
    · rw [if_neg h]
      by_cases hb : col Q = col P
      · have hq : p Q ≠ p P := fun he => h (same P Q hP hQ he hb)
        simpa only [w, if_pos hb, en Q hQ, if_neg hq] using
          valpow (p P) (p Q) (hp Q hQ).1 (e Q)
      · simp [w, hb]
  have Ncons (b : Bool) (Q : A) (s : Multiset A) :
      N b (Q ::ₘ s) = w b Q * N b s := by
    simp [N]
  have eval (P : A) (hP : Good P) (s : Multiset A)
      (hs : ∀ Q ∈ s, Good Q) :
      N (col P) s ≠ 0 ∧
        (N (col P) s).factorization (p P) = e P * s.count P := by
    induction s using Multiset.induction_on with
    | empty => simp [N, Nat.factorization_one]
    | @cons Q s ih =>
      have hQ : Good Q := hs Q (by simp)
      obtain ⟨hn, hv⟩ := ih (fun T hT => hs T (by simp [hT]))
      have hw := wne (col P) Q hQ
      rw [Ncons]
      refine ⟨mul_ne_zero hw hn, ?_⟩
      rw [Nat.factorization_mul hw hn, Finsupp.add_apply, wval P Q hP hQ, hv]
      by_cases h : Q = P
      · subst Q
        have hcnt : (P ::ₘ s).count P = s.count P + 1 := by simp
        rw [if_pos rfl, hcnt, Nat.mul_add, Nat.mul_one]
        ac_rfl
      · have hcnt : (Q ::ₘ s).count P = s.count P := by
          first
          | exact Multiset.count_cons_of_ne (Ne.symm h) _
          | exact Multiset.count_cons_of_ne h _
          | simp [Multiset.count_cons, h, Ne.symm h]
        simp only [if_neg h, hcnt, zero_add]
  have norm_mul (P Q : A) : Ideal.absNorm (P * Q) = Ideal.absNorm P * Ideal.absNorm Q := by
    first
    | exact map_mul Ideal.absNorm P Q
    | exact Ideal.absNorm_mul P Q
    | exact?
  have norm_one : Ideal.absNorm (1 : A) = 1 := by
    first
    | exact map_one Ideal.absNorm
    | exact Ideal.absNorm_one
    | exact?
  have wprod (Q : A) : w false Q * w true Q = Ideal.absNorm Q := by
    cases h : col Q <;> simp [w, h]
  have Nprod (s : Multiset A) : N false s * N true s = Ideal.absNorm s.prod := by
    induction s using Multiset.induction_on with
    | empty => simpa only [N, Multiset.map_zero, Multiset.prod_zero, one_mul] using norm_one.symm
    | @cons Q s ih =>
      rw [Ncons, Ncons, Multiset.prod_cons, norm_mul, ← ih, ← wprod Q]
      ac_rfl
  let S (I : {I : A // I ≠ ⊥}) : Multiset A :=
    UniqueFactorizationMonoid.normalizedFactors I.val
  have goodS (I : {I : A // I ≠ ⊥}) (P : A) (h : P ∈ S I) : Good P := by
    change P ∈ UniqueFactorizationMonoid.normalizedFactors I.val at h
    have hprime : Prime P := by
      first
      | exact UniqueFactorizationMonoid.prime_of_normalized_factor h
      | exact UniqueFactorizationMonoid.prime_of_normalizedFactors h
      | exact?
    refine ⟨hprime.ne_zero, ?_⟩
    first
    | exact Ideal.isPrime_of_prime hprime
    | have hh := Ideal.prime_iff_isPrime.mp hprime
      tauto
    | have hh := (Ideal.prime_iff_isPrime hprime.ne_zero).mp hprime
      tauto
    | exact?
  have assoc_eq (P Q : A) (h : Associated P Q) : P = Q := by
    obtain ⟨u, hu⟩ := h
    have hu' : (↑u : A) = 1 := by
      have htop : (1 : A) = ⊤ := by rw [Ideal.one_eq_top]
      rw [htop]
      apply top_unique
      calc
        (⊤ : A) = (1 : A) := htop.symm
        _ = (↑u : A) * (↑(u⁻¹) : A) := by simp
        _ ≤ (↑u : A) := by
          first
          | exact Ideal.mul_le_left
          | exact?
    simpa only [hu', mul_one] using hu
  have prodS (I : {I : A // I ≠ ⊥}) : (S I).prod = I.val := by
    apply assoc_eq
    have hi : I.val ≠ 0 := I.property
    change Associated (UniqueFactorizationMonoid.normalizedFactors I.val).prod I.val
    first
    | exact UniqueFactorizationMonoid.prod_normalizedFactors hi
    | exact (UniqueFactorizationMonoid.prod_normalizedFactors hi).symm
    | exact?
  let f (I : {I : A // I ≠ ⊥}) : ℕ × ℕ := (N false (S I), N true (S I))
  refine ⟨f, ?_, ?_⟩
  · intro I J hij
    have hs : S I = S J := by
      refine Multiset.ext.mpr ?_
      intro P
      by_cases hP : Good P
      · have hn : N (col P) (S I) = N (col P) (S J) := by
          cases h : col P with
          | false => simpa only [h] using (congrArg Prod.fst hij)
          | true => simpa only [h] using (congrArg Prod.snd hij)
        have hvI := (eval P hP (S I) (goodS I)).2
        have hvJ := (eval P hP (S J) (goodS J)).2
        have hh : e P * (S I).count P = e P * (S J).count P := by
          rw [← hvI, hn, hvJ]
        by_cases he : Ideal.absNorm P = p P
        · simpa only [e, if_pos he, one_mul] using hh
        · have hh' : 2 * (S I).count P = 2 * (S J).count P := by
            simpa only [e, if_neg he] using hh
          omega
      · have hI : P ∉ S I := fun hm => hP (goodS I P hm)
        have hJ : P ∉ S J := fun hm => hP (goodS J P hm)
        rw [Multiset.count_eq_zero.mpr hI, Multiset.count_eq_zero.mpr hJ]
    apply Subtype.ext
    exact (prodS I).symm.trans ((congrArg Multiset.prod hs).trans (prodS J))
  · intro I
    change N false (S I) * N true (S I) = Ideal.absNorm I.val
    rw [Nprod, prodS]

theorem L4 : ∀ n : ℕ, 0 < n → (Finset.Icc 1 n).sum (fun k : ℕ => (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro hn
      omega
  | succ n ih =>
      intro hn
      by_cases h : n = 0
      · subst n
        change (Finset.Icc (1 : ℕ) 1).sum (fun k : ℕ => (1 : ℝ) / (k : ℝ)) ≤
          1 + Real.log ((1 : ℕ) : ℝ)
        simp [Finset.Icc_self]
      · have hp : 0 < n := by omega
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp
        have hsR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / (n.succ : ℝ) ≤
            Real.log (n.succ : ℝ) - Real.log (n : ℝ) := by
          rw [Nat.cast_succ]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hnR hsR)
          rw [Real.log_div hnR.ne' hsR.ne'] at hlog
          have hfrac : (n : ℝ) / ((n : ℝ) + 1) - 1 =
              -((1 : ℝ) / ((n : ℝ) + 1)) := by
            field_simp [hsR.ne'] <;> ring
          rw [hfrac] at hlog
          linarith only [hlog]
        have hIcc : Finset.Icc 1 n.succ = insert n.succ (Finset.Icc 1 n) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : n.succ ∉ Finset.Icc 1 n := by
          intro hk
          have hle := (Finset.mem_Icc.mp hk).2
          omega
        rw [hIcc, Finset.sum_insert hnot]
        linarith only [ih hp, hstep]

theorem L5 : ∀ n : ℕ, 0 < n →
    (((((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter
      (fun ab : ℕ × ℕ => ab.1 * ab.2 ≤ n)).card : ℕ) : ℝ) ≤
      (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  intro n hn
  let s : Finset ℕ := Finset.Icc 1 n
  have hpos (a : ℕ) (ha : a ∈ s) : 0 < a := by
    have h : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    omega
  have hfiber (a : ℕ) (ha : a ∈ s) :
      s.filter (fun b => a * b ≤ n) = Finset.Icc 1 (n / a) := by
    ext b
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hb, _⟩, hab⟩
      refine ⟨hb, (Nat.le_div_iff_mul_le (hpos a ha)).2 ?_⟩
      simpa [Nat.mul_comm] using hab
    · rintro ⟨hb, hba⟩
      refine ⟨⟨hb, hba.trans (Nat.div_le_self n a)⟩, ?_⟩
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (hpos a ha)).1 hba
  have hIcc (m : ℕ) : (Finset.Icc 1 m).card = m := by
    rw [Nat.card_Icc] <;> omega
  have hcard :
      ((s.product s).filter (fun ab => ab.1 * ab.2 ≤ n)).card =
        s.sum (fun a => n / a) := by
    calc
      _ = ((s.product s).filter (fun ab => ab.1 * ab.2 ≤ n)).sum
          (fun _ => (1 : ℕ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = (s.product s).sum (fun ab => if ab.1 * ab.2 ≤ n then (1 : ℕ) else 0) := by
        rw [Finset.sum_filter]
      _ = s.sum (fun a => s.sum (fun b => if a * b ≤ n then (1 : ℕ) else 0)) := by
        change (s ×ˢ s).sum
          (fun ab : ℕ × ℕ => if ab.1 * ab.2 ≤ n then (1 : ℕ) else 0) = _
        rw [Finset.sum_product]
      _ = s.sum (fun a => n / a) := by
        apply Finset.sum_congr rfl
        intro a ha
        calc
          _ = (s.filter (fun b => a * b ≤ n)).sum (fun _ => (1 : ℕ)) := by
            rw [Finset.sum_filter]
          _ = (Finset.Icc 1 (n / a)).card := by
            simp [hfiber a ha, Finset.sum_const, nsmul_eq_mul]
          _ = n / a := hIcc (n / a)
  change (((s.product s).filter (fun ab => ab.1 * ab.2 ≤ n)).card : ℝ) ≤
    (n : ℝ) * (1 + Real.log (n : ℝ))
  rw [hcard, Nat.cast_sum]
  calc
    s.sum (fun a => ((n / a : ℕ) : ℝ)) ≤ s.sum (fun a => (n : ℝ) / (a : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hpos a ha
      apply (le_div_iff₀ haR).2
      exact_mod_cast (Nat.div_mul_le_self n a)
    _ = (n : ℝ) * s.sum (fun a => (1 : ℝ) / (a : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [div_eq_mul_inv]
    _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (L4 n hn) (Nat.cast_nonneg n)

theorem L6_aux1 (a b n : ℕ) (h0 : a * b ≠ 0) (hle : a * b ≤ n) :
    (a, b) ∈ ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ≤ n) := by
  have ha : a ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  have hb : b ≠ 0 := fun h => h0 (by rw [h, mul_zero])
  have ha' : a ≤ a * b := by
    first
    | exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb)
    | exact Nat.le_mul_of_pos_right (Nat.pos_of_ne_zero hb)
    | nlinarith [Nat.pos_of_ne_zero hb, Nat.zero_le a]
  have hb' : b ≤ a * b := by
    first
    | exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)
    | exact Nat.le_mul_of_pos_left (Nat.pos_of_ne_zero ha)
    | nlinarith [Nat.pos_of_ne_zero ha, Nat.zero_le b]
  first
  | (rw [Finset.mem_filter]
     exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ a), (by omega : a ≤ n)⟩,
       Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ b), (by omega : b ≤ n)⟩⟩, hle⟩)
  | (simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
     omega)
  | (simp [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
     omega)

theorem L6 : ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K], Module.finrank ℚ K = 2 → let M : ℝ := (2 / Real.pi) * Real.sqrt |(NumberField.discr K : ℝ)|; 1 ≤ M ∧ (NumberField.classNumber K : ℝ) ≤ M * (1 + Real.log M) := by
  intro K _ _ _ hK M
  have hMdef : M = (2 / Real.pi) * Real.sqrt |(NumberField.discr K : ℝ)| := rfl
  have hc : NumberField.InfinitePlace.nrComplexPlaces K ≤ 1 := by
    first
    | (have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
       omega)
    | (have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
       simp only [NumberField.InfinitePlace.nrComplexPlaces]
       omega)
    | (have h := NumberField.IsTotallyComplex.finrank (K := K)
       omega)
    | (have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
       unfold NumberField.InfinitePlace.nrComplexPlaces
       omega)
    | (have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
       have h2 : NumberField.InfinitePlace.nrComplexPlaces K
           = Fintype.card {w : NumberField.InfinitePlace K // w.IsComplex} := rfl
       omega)
  have hne : ∀ I : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))),
      (I : Ideal (NumberField.RingOfIntegers K)) ≠ ⊥ := by
    intro I h
    have h0 : (I : Ideal (NumberField.RingOfIntegers K)) ≠ 0 := by
      first
      | exact nonZeroDivisors.coe_ne_zero I
      | exact nonZeroDivisors.ne_zero I.2
    first
    | exact h0 (by rw [h, Ideal.zero_eq_bot])
    | exact h0 (by rw [h]; rfl)
    | exact h0 (by rw [h]; exact Submodule.zero_eq_bot.symm)
    | exact h0 (by simp [h])
  have hpos : ∀ I : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))),
      Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) ≠ 0 :=
    fun I h => hne I (Ideal.absNorm_eq_zero_iff.mp h)
  have hbound : ∀ C : ClassGroup (NumberField.RingOfIntegers K),
      ∃ I : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))), ClassGroup.mk0 I = C ∧
        (Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) : ℝ) ≤ M := by
    intro C
    have hex : ∃ I : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers K))), ClassGroup.mk0 I = C ∧
        (Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) : ℝ) ≤
          (4 / Real.pi) ^ (NumberField.InfinitePlace.nrComplexPlaces K) *
            (1 / 2 * Real.sqrt |(NumberField.discr K : ℝ)|) := by
      obtain ⟨I, h1, h2⟩ := NumberField.exists_ideal_in_class_of_norm_le C
      refine ⟨I, h1, h2.trans (le_of_eq ?_)⟩
      rw [hK]
      first
      | (rw [Nat.factorial_two]; push_cast; ring)
      | (simp only [Nat.factorial_two, Nat.cast_ofNat]; ring)
      | (norm_num [Nat.factorial_two]; done)
      | (norm_num [Nat.factorial]; done)
      | (norm_num [Nat.factorial_two]; ring)
      | (simp [Nat.factorial]; ring)
    obtain ⟨I, h1, h2⟩ := hex
    refine ⟨I, h1, ?_⟩
    rw [hMdef]
    have hs := Real.sqrt_nonneg |(NumberField.discr K : ℝ)|
    have hp := Real.pi_pos
    have h4 := Real.pi_le_four
    rcases (show NumberField.InfinitePlace.nrComplexPlaces K = 0 ∨
        NumberField.InfinitePlace.nrComplexPlaces K = 1 by omega) with h0 | h0
    · rw [h0] at h2
      have hh : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
        first
        | (rw [le_div_iff₀ hp]; linarith)
        | (rw [le_div_iff hp]; linarith)
        | (rw [div_le_div_iff (by norm_num) hp]; linarith)
      calc _ ≤ _ := h2
        _ = 1 / 2 * Real.sqrt |(NumberField.discr K : ℝ)| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh hs
    · rw [h0] at h2
      calc _ ≤ _ := h2
        _ = _ := by ring
  have hM1 : 1 ≤ M := by
    obtain ⟨I, -, hI⟩ := hbound 1
    have h1 : 1 ≤ Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) :=
      Nat.one_le_iff_ne_zero.mpr (hpos I)
    have h1' : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊M⌋₊ := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    rw [hn]; exact Nat.le_floor (by rw [Nat.cast_one]; exact hM1)
  have hnM : (n : ℝ) ≤ M := by rw [hn]; exact Nat.floor_le hM0
  choose rep hrep1 hrep2 using hbound
  obtain ⟨f, hf, hfprod⟩ := L3 K hK
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (ℕ × ℕ),
      S = ((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ≤ n) :=
    ⟨_, rfl⟩
  have hmem : ∀ C, f ⟨(rep C : Ideal (NumberField.RingOfIntegers K)), hne (rep C)⟩ ∈ S := by
    intro C
    obtain ⟨x, hx⟩ : ∃ x : {I : Ideal (NumberField.RingOfIntegers K) // I ≠ ⊥},
        x = ⟨(rep C : Ideal (NumberField.RingOfIntegers K)), hne (rep C)⟩ := ⟨_, rfl⟩
    rw [← hx]
    have hp := hfprod x
    have hxv : x.val = (rep C : Ideal (NumberField.RingOfIntegers K)) := by subst hx; rfl
    rw [hxv] at hp
    have hle : Ideal.absNorm (rep C : Ideal (NumberField.RingOfIntegers K)) ≤ n := by
      rw [hn]; exact Nat.le_floor (hrep2 C)
    rw [hSdef]
    have := L6_aux1 (f x).1 (f x).2 n (by rw [hp]; exact hpos (rep C)) (by rw [hp]; exact hle)
    exact this
  let g : ClassGroup (NumberField.RingOfIntegers K) → S :=
    fun C => ⟨f ⟨(rep C : Ideal (NumberField.RingOfIntegers K)), hne (rep C)⟩, hmem C⟩
  have hg : Function.Injective g := by
    intro C1 C2 h
    have h1 : f ⟨(rep C1 : Ideal (NumberField.RingOfIntegers K)), hne (rep C1)⟩ =
        f ⟨(rep C2 : Ideal (NumberField.RingOfIntegers K)), hne (rep C2)⟩ := congrArg Subtype.val h
    have h2 := hf h1
    have h3 : (rep C1 : Ideal (NumberField.RingOfIntegers K)) =
        (rep C2 : Ideal (NumberField.RingOfIntegers K)) := by
      first
      | exact Subtype.mk.inj h2
      | exact congrArg (fun x : {I : Ideal (NumberField.RingOfIntegers K) // I ≠ ⊥} => x.val) h2
      | exact (Subtype.ext_iff.mp h2)
      | simpa using h2
    have h4 : rep C1 = rep C2 := Subtype.ext h3
    calc C1 = ClassGroup.mk0 (rep C1) := (hrep1 C1).symm
      _ = ClassGroup.mk0 (rep C2) := by rw [h4]
      _ = C2 := hrep1 C2
  have hcard : NumberField.classNumber K ≤ S.card := by
    have h := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe] at h
    first
    | exact h
    | (unfold NumberField.classNumber; convert h)
    | (rw [NumberField.classNumber]; convert h)
    | (simp only [NumberField.classNumber]; convert h)
  have hS : ((S.card : ℕ) : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    rw [hSdef]; exact L5 n (by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1R
  have hlog : Real.log (n : ℝ) ≤ Real.log M := by
    first
    | exact Real.log_le_log (by linarith) hnM
    | exact Real.log_le_log_of_le (by linarith) hnM
    | exact (Real.log_le_log_iff (by linarith) (by linarith)).mpr hnM
  refine ⟨hM1, ?_⟩
  have hcardR : (NumberField.classNumber K : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  calc (NumberField.classNumber K : ℝ) ≤ (S.card : ℝ) := hcardR
    _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := hS
    _ ≤ M * (1 + Real.log M) := mul_le_mul hnM (by linarith) (by linarith) hM0

theorem L7 : ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K], Module.finrank ℚ K = 2 → NumberField.dedekindZeta_residue K ≤ Real.exp 1 * Real.log |(NumberField.discr K : ℝ)| := by
  intro K _ _ _ hdeg
  classical
  haveI : NumberField.IsTotallyComplex K := inferInstance
  -- signature (0,1)
  have hr : NumberField.InfinitePlace.nrRealPlaces K = 0 := by
    first
    | exact NumberField.IsTotallyComplex.nrRealPlaces_eq_zero
    | exact NumberField.IsTotallyComplex.nrRealPlaces_eq_zero K
    | exact NumberField.InfinitePlace.nrRealPlaces_eq_zero_iff.mpr inferInstance
    | simp
  have hsig : NumberField.InfinitePlace.nrRealPlaces K +
      2 * NumberField.InfinitePlace.nrComplexPlaces K = Module.finrank ℚ K := by
    first
    | exact NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    | exact NumberField.InfinitePlace.card_add_two_mul_card_eq_rank
    | exact NumberField.InfinitePlace.nrRealPlaces_add_two_mul_nrComplexPlaces K
    | exact NumberField.InfinitePlace.nrRealPlaces_add_two_mul_nrComplexPlaces
  have hc : NumberField.InfinitePlace.nrComplexPlaces K = 1 := by omega
  have hcard : Fintype.card (NumberField.InfinitePlace K) = 1 := by
    have h : Fintype.card (NumberField.InfinitePlace K) =
        NumberField.InfinitePlace.nrRealPlaces K +
          NumberField.InfinitePlace.nrComplexPlaces K := by
      first
      | exact NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
      | exact NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces
    omega
  haveI hSubP : Subsingleton (NumberField.InfinitePlace K) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  haveI hE : ∀ w : NumberField.InfinitePlace K,
      IsEmpty {v : NumberField.InfinitePlace K // v ≠ w} :=
    fun w => ⟨fun v => v.2 (Subsingleton.elim _ _)⟩
  have hrank : NumberField.Units.rank K = 0 := by
    first
    | simp [NumberField.Units.rank, hcard]
    | (show Fintype.card (NumberField.InfinitePlace K) - 1 = 0; omega)
  haveI hEF : IsEmpty (Fin (NumberField.Units.rank K)) :=
    ⟨fun i => by have hi := i.2; omega⟩
  -- regulator = 1
  have hreg : NumberField.Units.regulator K = 1 := by
    first
    | (haveI hSub : Subsingleton (NumberField.Units.unitLattice K) :=
          ⟨fun a b => Subtype.ext (funext fun i => ((hE _).false i).elim)⟩
       rw [NumberField.Units.regulator,
         ZLattice.covolume_eq_det (NumberField.Units.unitLattice K)
           (Module.Basis.empty _)]
       simp)
    | (haveI hSub : Subsingleton (NumberField.Units.unitLattice K) :=
          ⟨fun a b => Subtype.ext (funext fun i => ((hE _).false i).elim)⟩
       unfold NumberField.Units.regulator
       rw [ZLattice.covolume_eq_det (NumberField.Units.unitLattice K)
           (Module.Basis.empty _)]
       simp)
    | (rw [NumberField.Units.regulator_eq_det' (K := K) (Equiv.equivOfIsEmpty _ _)]
       simp)
    | (rw [NumberField.Units.regulator_eq_det (K := K) (Classical.arbitrary _)
         (Equiv.equivOfIsEmpty _ _)]
       simp)
  -- torsion order ≥ 2
  have hne : (1 : (NumberField.RingOfIntegers K)ˣ) ≠ -1 := by
    intro h
    have h1 : (1 : NumberField.RingOfIntegers K) = -1 := by
      have := congrArg Units.val h
      simpa using this
    have h2 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h1
    simp only [map_one, map_neg] at h2
    have h3 : (2 : K) = 0 := by linear_combination h2
    exact two_ne_zero h3
  have hfin : IsOfFinOrder (-1 : (NumberField.RingOfIntegers K)ˣ) := by
    first
    | exact isOfFinOrder_neg_one
    | exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp [pow_two]⟩
  have hm : (-1 : (NumberField.RingOfIntegers K)ˣ) ∈ NumberField.Units.torsion K := by
    first
    | exact hfin
    | exact (CommGroup.mem_torsion _ _).mpr hfin
    | exact (CommGroup.mem_torsion _).mpr hfin
    | simpa [NumberField.Units.torsion, CommGroup.mem_torsion] using hfin
  have hnt : Nontrivial (NumberField.Units.torsion K) :=
    ⟨⟨1, ⟨-1, hm⟩, fun h => hne (congrArg Subtype.val h)⟩⟩
  have hT : 2 ≤ NumberField.Units.torsionOrder K := by
    first
    | exact Finite.one_lt_card_iff_nontrivial.mpr hnt
    | exact Fintype.one_lt_card_iff_nontrivial.mpr hnt
    | (unfold NumberField.Units.torsionOrder
       exact Finite.one_lt_card_iff_nontrivial.mpr hnt)
    | (unfold NumberField.Units.torsionOrder
       exact Fintype.one_lt_card_iff_nontrivial.mpr hnt)
    | (unfold NumberField.Units.torsionOrder
       rw [Nat.card_eq_fintype_card]
       exact Fintype.one_lt_card_iff_nontrivial.mpr hnt)
  have hT2R : (2 : ℝ) ≤ (NumberField.Units.torsionOrder K : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (NumberField.Units.torsionOrder K : ℝ) := by linarith
  -- L6
  have h6 := L6 K hdeg
  dsimp only at h6
  obtain ⟨hM, hcl⟩ := h6
  have h1 : Real.pi ≤ 2 * Real.sqrt |(NumberField.discr K : ℝ)| := by
    have := hM
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos] at this
    linarith
  have hS : 0 < Real.sqrt |(NumberField.discr K : ℝ)| := by
    linarith [Real.pi_pos]
  have hh0 : (0 : ℝ) ≤ (NumberField.classNumber K : ℝ) := Nat.cast_nonneg _
  -- residue ≤ π h / √D
  have hres : NumberField.dedekindZeta_residue K ≤
      Real.pi * (NumberField.classNumber K : ℝ) / Real.sqrt |(NumberField.discr K : ℝ)| := by
    simp only [NumberField.dedekindZeta_residue, hr, hc, hreg, pow_zero, pow_one,
      one_mul, mul_one, Int.cast_abs]
    have hkey := mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hh0) hS.le)
      (sub_nonneg.mpr hT2R)
    first
    | (rw [div_le_div_iff₀ (mul_pos hTpos hS) hS]; nlinarith [hkey])
    | (rw [div_le_div_iff₀ (mul_pos hS hTpos) hS]; nlinarith [hkey])
    | (rw [div_le_div_iff_of_pos (mul_pos hTpos hS) hS]; nlinarith [hkey])
  set D : ℝ := |(NumberField.discr K : ℝ)| with hDdef
  have hD0 : 0 ≤ D := abs_nonneg _
  have ha : 0 < (2 : ℝ) / Real.pi := by positivity
  -- π h / √D ≤ 2 (1 + log M)
  have hpi2 : Real.pi * (2 / Real.pi) = 2 := by
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ Real.pi_ne_zero])
    | (field_simp; done)
    | (field_simp; ring)
  have hscale : Real.pi * (NumberField.classNumber K : ℝ) / Real.sqrt D ≤
      2 * (1 + Real.log (2 / Real.pi * Real.sqrt D)) := by
    rw [div_le_iff₀ hS]
    calc Real.pi * (NumberField.classNumber K : ℝ)
        ≤ Real.pi * (2 / Real.pi * Real.sqrt D *
            (1 + Real.log (2 / Real.pi * Real.sqrt D))) :=
          mul_le_mul_of_nonneg_left hcl Real.pi_pos.le
      _ = (Real.pi * (2 / Real.pi)) * Real.sqrt D *
            (1 + Real.log (2 / Real.pi * Real.sqrt D)) := by ring
      _ = 2 * Real.sqrt D * (1 + Real.log (2 / Real.pi * Real.sqrt D)) := by rw [hpi2]
      _ = 2 * (1 + Real.log (2 / Real.pi * Real.sqrt D)) * Real.sqrt D := by ring
  -- log M
  have hlogM : Real.log (2 / Real.pi * Real.sqrt D) =
      Real.log (2 / Real.pi) + Real.log D / 2 := by
    rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hS), Real.log_sqrt hD0]
  have ha' : (2 : ℝ) / Real.pi ≤ 2 / 3 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hloga : Real.log (2 / Real.pi) ≤ -(1 / 3) := by
    linarith [Real.log_le_sub_one_of_pos ha]
  -- D ≥ 3
  have h32 : (3 : ℝ) / 2 < Real.sqrt D := by linarith [Real.pi_gt_three]
  have hD2 : (2 : ℝ) < D := by
    nlinarith [Real.sq_sqrt hD0, h32]
  have hcast : ((|NumberField.discr K| : ℤ) : ℝ) = D := by
    rw [hDdef, Int.cast_abs]
  have h2i : (2 : ℤ) < |NumberField.discr K| := by
    have h := hD2
    rw [← hcast] at h
    exact_mod_cast h
  have h3i : (3 : ℤ) ≤ |NumberField.discr K| := by
    first
    | omega
    | exact h2i
  have hD3 : (3 : ℝ) ≤ D := by
    rw [← hcast]
    exact_mod_cast h3i
  -- exp bounds
  have heup : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have helow : (5 : ℝ) / 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlogD : 1 ≤ Real.log D := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hmul : (Real.exp 1 - 1) * 1 ≤ (Real.exp 1 - 1) * Real.log D :=
    mul_le_mul_of_nonneg_left hlogD (by linarith)
  calc NumberField.dedekindZeta_residue K
      ≤ Real.pi * (NumberField.classNumber K : ℝ) / Real.sqrt D := hres
    _ ≤ 2 * (1 + Real.log (2 / Real.pi * Real.sqrt D)) := hscale
    _ ≤ Real.log D + 4 / 3 := by rw [hlogM]; linarith
    _ ≤ Real.exp 1 * Real.log D := by nlinarith [hmul, helow]

theorem L8 : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 1 → |(NumberField.discr F : ℝ)| = 1 ∧ 1 ≤ NumberField.dedekindZeta_residue F := by
  intro F _ _ hF
  have hbot : (⊥ : Subalgebra ℚ F) = ⊤ := by
    first
    | exact Subalgebra.bot_eq_top_of_finrank_eq_one hF
    | exact (Subalgebra.eq_bot_of_finrank_one (by rw [Subalgebra.finrank_top]; exact hF)).symm
    | exact Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr hF
  let e : ℚ ≃ₐ[ℚ] F :=
    (Algebra.botEquiv ℚ F).symm.trans ((Subalgebra.equivOfEq _ _ hbot).trans Subalgebra.topEquiv)
  have hd : NumberField.discr F = 1 := by
    first
    | exact (NumberField.discr_eq_discr_of_algEquiv ℚ e).symm.trans NumberField.discr_rat
    | (rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e]; exact NumberField.discr_rat)
    | (rw [← NumberField.discr_eq_discr_of_algEquiv (K := ℚ) e]; exact NumberField.discr_rat)
  have hd' : |(NumberField.discr F : ℝ)| = 1 := by rw [hd]; simp
  refine ⟨hd', ?_⟩
  have hsig : NumberField.InfinitePlace.nrRealPlaces F
      + 2 * NumberField.InfinitePlace.nrComplexPlaces F = 1 := by
    first
    | (have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
       rw [hF] at h; exact h)
    | (have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := F)
       rw [hF] at h; exact h)
    | (have h := NumberField.InfinitePlace.nrRealPlaces_add_two_mul_nrComplexPlaces F
       rw [hF] at h; exact h)
  have hr1 : NumberField.InfinitePlace.nrRealPlaces F = 1 := by omega
  have hr2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := by omega
  have hcardle : Fintype.card (NumberField.InfinitePlace F) ≤ 1 := by
    first
    | (have h := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
       omega)
    | (have h := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
       omega)
  have hrank : NumberField.Units.rank F = 0 := by
    first
    | (unfold NumberField.Units.rank; omega)
    | (simp only [NumberField.Units.rank]; omega)
  have hreg : NumberField.Units.regulator F = 1 := by
    first
    | exact NumberField.Units.regulator_eq_one_of_rank_eq_zero hrank
    | exact NumberField.Units.regulator_eq_one_of_rank_eq_zero F hrank
    | exact NumberField.Units.regulator_of_rank_eq_zero hrank
    | (have hsub : Subsingleton (NumberField.InfinitePlace F) :=
         Fintype.card_le_one_iff_subsingleton.mp hcardle
       have w' : NumberField.InfinitePlace F := Classical.arbitrary _
       haveI : IsEmpty {w : NumberField.InfinitePlace F // w ≠ w'} :=
         ⟨fun w => w.2 (Subsingleton.elim _ _)⟩
       have hcard : Fintype.card {w : NumberField.InfinitePlace F // w ≠ w'}
           = Fintype.card (Fin (NumberField.Units.rank F)) := by
         rw [Fintype.card_eq_zero, Fintype.card_fin, hrank]
       first
       | (rw [NumberField.Units.regulator_eq_det F w' (Fintype.equivOfCardEq hcard)]
          simp [Matrix.det_isEmpty])
       | (rw [NumberField.Units.regulator_eq_det w' (Fintype.equivOfCardEq hcard)]
          simp [Matrix.det_isEmpty]))
  have hodd : Odd (Module.finrank ℚ F) := by rw [hF]; exact odd_one
  have htor : NumberField.Units.torsionOrder F = 2 := by
    first
    | exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank hodd
    | exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank F hodd
    | exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (K := F) hodd
  have hc0 : 0 < NumberField.classNumber F := by
    first
    | exact NumberField.classNumber_pos F
    | exact NumberField.classNumber_pos
    | (unfold NumberField.classNumber; exact Fintype.card_pos)
    | (simp only [NumberField.classNumber]; exact Fintype.card_pos)
  have hc1 : 1 ≤ NumberField.classNumber F := hc0
  have hc : (1 : ℝ) ≤ (NumberField.classNumber F : ℝ) := by exact_mod_cast hc1
  first
  | unfold NumberField.dedekindZeta_residue
  | simp only [NumberField.dedekindZeta_residue]
  | rw [NumberField.dedekindZeta_residue_def]
  try simp only [hr1, hr2, hreg, htor, hd]
  try push_cast
  try norm_num
  all_goals first
    | exact hc
    | exact hc1
    | omega
    | linarith
    | (field_simp; linarith)
    | simpa using hc
    | nlinarith

theorem L9 : ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    (b ε : ℝ), 0 < ε →
    NumberField.dedekindZeta_residue K ≤ NumberField.dedekindZeta_residue F * b →
    Filter.Eventually
      (fun s : ℝ => ‖NumberField.dedekindZeta K (s : ℂ)‖ ≤
        ‖NumberField.dedekindZeta F (s : ℂ)‖ * (b + ε))
      (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := by
  intro K F _ _ _ _ b ε hε hle
  have hpos : ∀ (E : Type) [Field E] [NumberField E],
      0 < NumberField.dedekindZeta_residue E := by
    intro E _ _
    first
    | exact NumberField.dedekindZeta_residue_pos E
    | positivity
    | exact?
  have hlim : ∀ (E : Type) [Field E] [NumberField E],
      Filter.Tendsto (fun s : ℝ => (s - 1) * ‖NumberField.dedekindZeta E (s : ℂ)‖)
        (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds (NumberField.dedekindZeta_residue E)) := by
    intro E _ _
    first
    | exact OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.tendsto_norm E
    | exact tendsto_norm E
    | exact?
    | have ht : Filter.Tendsto
          (fun s : ℝ => ((s - 1 : ℝ) : ℂ) * NumberField.dedekindZeta E (s : ℂ))
          (nhdsWithin (1 : ℝ) (Set.Ioi 1))
          (nhds (NumberField.dedekindZeta_residue E : ℂ)) := by
        first
        | exact?
        | simp only [Complex.ofReal_sub, Complex.ofReal_one]
          exact?
      have hn := ht.norm
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos E)] at hn
      refine hn.congr' ?_
      have hmem : Filter.Eventually (fun s : ℝ => s ∈ Set.Ioi (1 : ℝ))
          (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := self_mem_nhdsWithin
      filter_upwards [hmem] with s hs
      have hspos : 0 < s - 1 := sub_pos.mpr hs
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
  have hlt : NumberField.dedekindZeta_residue K <
      NumberField.dedekindZeta_residue F * (b + ε) :=
    hle.trans_lt (mul_lt_mul_of_pos_left (by linarith) (hpos F))
  have he := (hlim K).eventually_lt ((hlim F).mul_const (b + ε)) hlt
  filter_upwards [he, self_mem_nhdsWithin] with s hs hs1
  have hspos : 0 < s - 1 := sub_pos.mpr hs1
  change (s - 1) * ‖NumberField.dedekindZeta K (s : ℂ)‖ <
    ((s - 1) * ‖NumberField.dedekindZeta F (s : ℂ)‖) * (b + ε) at hs
  rw [mul_assoc] at hs
  apply le_of_not_gt
  intro h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h.le hspos.le)) hs

theorem L10 :
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K],
      let F := NumberField.maximalRealSubfield K
      let d := Module.finrank ℚ F
      d = 1 → ∀ ε : ℝ, 0 < ε →
        Filter.Eventually
          (fun s : ℝ =>
            ‖NumberField.dedekindZeta K (s : ℂ)‖ ≤
              ‖NumberField.dedekindZeta F (s : ℂ)‖ *
                (2 * (Real.exp 1 *
                  Real.log (|(NumberField.discr K : ℝ)| /
                    |(NumberField.discr F : ℝ)|) / (2 * (d : ℝ))) ^ d + ε))
          (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := by
  intro K _ _ _ F d hd ε hε
  have hdF : Module.finrank ℚ F = 1 := hd
  have hFK : Module.finrank F K = 2 := by
    first
    | exact Algebra.IsQuadraticExtension.finrank_eq_two F K
    | exact Algebra.IsQuadraticExtension.finrank_eq_two
    | exact?
  have hK : Module.finrank ℚ K = 2 := by
    calc
      Module.finrank ℚ K = Module.finrank ℚ F * Module.finrank F K :=
        (Module.finrank_mul_finrank ℚ F K).symm
      _ = 2 := by rw [hdF, hFK, one_mul]
  obtain ⟨hdisc, hresF⟩ := L8 F hdF
  have hresK := L7 K hK
  have hposK : 0 < NumberField.dedekindZeta_residue K := by
    first
    | exact NumberField.dedekindZeta_residue_pos K
    | exact NumberField.dedekindZeta_residue_pos
    | exact?
  have hb : 0 ≤ Real.exp 1 * Real.log |(NumberField.discr K : ℝ)| :=
    hposK.le.trans hresK
  have hcompare :
      NumberField.dedekindZeta_residue K ≤
        NumberField.dedekindZeta_residue F *
          (Real.exp 1 * Real.log |(NumberField.discr K : ℝ)|) := by
    refine hresK.trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hresF hb
  have hcoeff :
      2 * (Real.exp 1 * Real.log (|(NumberField.discr K : ℝ)| /
        |(NumberField.discr F : ℝ)|) / (2 * (d : ℝ))) ^ d =
        Real.exp 1 * Real.log |(NumberField.discr K : ℝ)| := by
    simp only [hd, hdisc, Nat.cast_one, mul_one, div_one, pow_one] <;> ring
  simpa only [hcoeff] using
    (L9 K F (Real.exp 1 * Real.log |(NumberField.discr K : ℝ)|) ε hε hcompare)

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.H1 := by
  exact L10
