import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1

set_option maxHeartbeats 1000000 in
private theorem L1_aux1 (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) =
      ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d := by
  classical
  let S := n.primeFactors
  let P : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p ^ n.factorization p
  have htotal : P S = n := by
    simpa only [P, S, Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  have hF : ∀ t : Finset ℕ, t ⊆ S →
      P t ≠ 0 ∧ ∀ p : ℕ,
        (P t).factorization p = if p ∈ t then n.factorization p else 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        simp [P, Nat.factorization_one]
    | @insert a t ha ih =>
        intro ht
        have haS : a ∈ n.primeFactors := ht (Finset.mem_insert_self a t)
        have hap := (Nat.mem_primeFactors.mp haS).1
        obtain ⟨ht0, htF⟩ := ih (fun _ hp => ht (Finset.mem_insert_of_mem hp))
        have ha0 : a ^ n.factorization a ≠ 0 := pow_ne_zero _ hap.ne_zero
        have hPi : P (insert a t) = a ^ n.factorization a * P t := by
          simp only [P, Finset.prod_insert ha]
        rw [hPi]
        refine ⟨mul_ne_zero ha0 ht0, ?_⟩
        intro p
        rw [Nat.factorization_mul ha0 ht0, Finsupp.add_apply, htF]
        by_cases hp : p = a
        · subst p
          simp [hap.factorization_pow, hap.factorization, Finsupp.single_apply, ha]
        · simp [hap.factorization_pow, hap.factorization, Finsupp.single_apply,
            hp, Ne.symm hp]
  have hmem : ∀ t : Finset ℕ, t ⊆ S → ∀ p : ℕ,
      p ∈ (P t).primeFactors ↔ p ∈ t := by
    intro t ht p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, (hF t ht).2 p]
    by_cases hp : p ∈ t
    · have hpS : p ∈ n.primeFactors := ht hp
      have hpn : n.factorization p ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        rwa [Nat.support_factorization]
      simp [hp, hpn]
    · simp [hp]
  have hsplit : ∀ t : Finset ℕ, t ⊆ S → P t * P (S \ t) = n := by
    intro t ht
    have hd : Disjoint t (S \ t) := Finset.disjoint_left.mpr (by
      intro p hp hq
      exact (Finset.mem_sdiff.mp hq).2 hp)
    have hu : t ∪ (S \ t) = S := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hp : p ∈ t
      · simp [hp, ht hp]
      · simp [hp]
    have hm : P (t ∪ (S \ t)) = P t * P (S \ t) := by
      simp only [P, Finset.prod_union hd]
    exact hm.symm.trans (by rw [hu]; exact htotal)
  calc
    _ = ∑ t ∈ S.powerset, P t := by
      change (∏ p ∈ S, (p ^ n.factorization p + 1)) = _
      rw [Finset.prod_add] <;> simp [P]
    _ = _ := by
      refine Finset.sum_bij (fun t _ => P t) ?_ ?_ ?_ ?_
      · intro t ht
        have htS := Finset.mem_powerset.mp ht
        have hcS : S \ t ⊆ S := fun _ hp => (Finset.mem_sdiff.mp hp).1
        have hm := hsplit t htS
        have hd : P t ∣ n := ⟨P (S \ t), hm.symm⟩
        have hq : n / P t = P (S \ t) :=
          mul_left_cancel₀ (hF t htS).1 ((Nat.mul_div_cancel' hd).trans hm.symm)
        apply Finset.mem_filter.mpr
        refine ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, ?_⟩
        rw [hq]
        change Nat.gcd (P t) (P (S \ t)) = 1
        by_contra hg
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
        have hpt : p ∈ t := (hmem t htS p).mp <|
          Nat.mem_primeFactors.mpr
            ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), (hF t htS).1⟩
        have hpc : p ∈ S \ t := (hmem (S \ t) hcS p).mp <|
          Nat.mem_primeFactors.mpr
            ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), (hF (S \ t) hcS).1⟩
        exact (Finset.mem_sdiff.mp hpc).2 hpt
      · intro t ht u hu he
        have he' := congrArg Nat.primeFactors he
        ext p
        rw [← hmem t (Finset.mem_powerset.mp ht) p,
          ← hmem u (Finset.mem_powerset.mp hu) p, he']
      · intro d hd
        obtain ⟨hdmem, hc⟩ := Finset.mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hdmem).1
        have hm : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hm0 : d * (n / d) ≠ 0 := by rwa [hm]
        have hd0 : d ≠ 0 := by
          intro h
          exact hm0 (by rw [h, zero_mul])
        have hq0 : n / d ≠ 0 := by
          intro h
          exact hm0 (by rw [h, mul_zero])
        have ht : d.primeFactors ⊆ S := by
          intro p hp
          obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
          exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hdvd, hn⟩
        refine ⟨d.primeFactors, Finset.mem_powerset.mpr ht, ?_⟩
        calc
          P d.primeFactors = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            apply Finset.prod_congr rfl
            intro p hp
            obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
            have hnot : p ∉ (n / d).primeFactors := by
              intro hpm
              have hg := Nat.dvd_gcd hpd (Nat.mem_primeFactors.mp hpm).2.1
              rw [show Nat.gcd d (n / d) = 1 from hc] at hg
              have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hg
              have hge := hpp.two_le
              omega
            have hz : (n / d).factorization p = 0 := by
              by_contra h
              apply hnot
              rw [← Nat.support_factorization, Finsupp.mem_support_iff]
              exact h
            have he := congrArg (fun x : ℕ => x.factorization p) hm
            change (d * (n / d)).factorization p = n.factorization p at he
            rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero] at he
            rw [he]
          _ = d := by
            simpa only [Finsupp.prod, Nat.support_factorization] using
              Nat.prod_factorization_pow_eq_self hd0
      · intro t ht
        rfl

private theorem L1_aux2 (T : Finset ℕ) (a : ℕ) (ha : a ∈ T) (f : ℕ → ℕ) :
    f a * (∏ p ∈ T.erase a, f p) = ∏ p ∈ T, f p := by
  calc
    _ = ∏ p ∈ insert a (T.erase a), f p := by
      rw [Finset.prod_insert (by simp : a ∉ T.erase a)]
    _ = _ := by rw [Finset.insert_erase ha]

set_option maxHeartbeats 1000000 in
private theorem L1_aux3 (n : ℕ) (hn : 0 < n)
    (htotal : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n)
    (hperfect : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n) :
    2 ∣ n := by
  by_contra hnot
  let S := n.primeFactors
  let f : ℕ → ℕ := fun p => p ^ n.factorization p + 1
  have htot : (∏ p ∈ S, p ^ n.factorization p) = n := htotal
  have hfac : (∏ p ∈ S, f p) = 2 * n := hperfect
  have heven (p : ℕ) (hp : p ∈ S) : 2 ∣ f p := by
    have hpd : p ∣ n :=
      (Nat.mem_primeFactors.mp (show p ∈ n.primeFactors from hp)).2.1
    have hpmod : p % 2 = 1 := by
      by_contra h
      have hz : p % 2 = 0 := by omega
      have h₂p : 2 ∣ p := ⟨p / 2, by omega⟩
      exact hnot (h₂p.trans hpd)
    have hpow (k : ℕ) : p ^ k % 2 = 1 := by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [pow_succ, Nat.mul_mod, ih, hpmod] <;> decide
    change 2 ∣ p ^ n.factorization p + 1
    have hh := hpow (n.factorization p)
    exact ⟨(p ^ n.factorization p + 1) / 2, by omega⟩
  by_cases hS : S = ∅
  · have h₁ : 1 = n := by
      simpa only [hS, Finset.prod_empty] using htot
    have h₂ : 1 = 2 * n := by
      simpa only [hS, Finset.prod_empty] using hfac
    omega
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  by_cases hT : S.erase p = ∅
  · have h₁ : p ^ n.factorization p = n := by
      simpa only [hT, Finset.prod_empty, mul_one] using
        (L1_aux2 S p hp (fun q => q ^ n.factorization q)).trans htot
    have h₂ : p ^ n.factorization p + 1 = 2 * n := by
      simpa only [hT, Finset.prod_empty, mul_one, f] using
        (L1_aux2 S p hp f).trans hfac
    have hn1 : n = 1 := by omega
    have hpm := Nat.mem_primeFactors.mp (show p ∈ n.primeFactors from hp)
    have hple : p ≤ n := Nat.le_of_dvd hn hpm.2.1
    have hpge : 2 ≤ p := hpm.1.two_le
    omega
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  obtain ⟨a, ha⟩ := heven p hp
  obtain ⟨b, hb⟩ := heven q (Finset.mem_erase.mp hq).2
  let R := ∏ r ∈ (S.erase p).erase q, f r
  have he : 2 * n = (2 * a) * ((2 * b) * R) := by
    calc
      _ = ∏ r ∈ S, f r := hfac.symm
      _ = _ := by
        dsimp only [R]
        rw [← L1_aux2 S p hp f, ← L1_aux2 (S.erase p) q hq f, ha, hb]
  have he' : 2 * n = 2 * (2 * (a * (b * R))) :=
    he.trans (by ac_rfl)
  exact hnot ⟨2 * (a * (b * R)), by omega⟩

set_option maxHeartbeats 1000000 in
theorem L1 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) →
    let S := n.primeFactors.erase 2
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ Squarefree (∏ p ∈ S, p) ∧
      (2 ^ n.factorization 2 + 1) * (∏ p ∈ S, (p + 1)) =
        2 ^ (n.factorization 2 + 1) * (∏ p ∈ S, p) := by
  intro n hn hsq
  dsimp only
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have htotal : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn0
  have hperfect : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n := by
    classical
    let U : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d))
    have hnU : n ∈ U := by
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩, ?_⟩
      simp [Nat.div_self (Nat.pos_of_ne_zero hn0)]
    have hproper : U.erase n = Erdos1052.properUnitaryDivisors n := by
      ext d
      have hpos : d ∣ n → 0 < d := by
        rintro ⟨k, hk⟩
        by_contra! h
        have hz : d = 0 := by omega
        exact hn0 (by simpa [hz] using hk)
      have hmul : d * (n / d) = n ↔ d ∣ n :=
        ⟨fun h => ⟨n / d, h.symm⟩, Nat.mul_div_cancel'⟩
      have hmul' : (n / d) * d = n ↔ d ∣ n := by
        rw [Nat.mul_comm, hmul]
      simp only [U, Erdos1052.properUnitaryDivisors]
      all_goals
        try unfold Erdos1052.unitaryDivisors
        try unfold Erdos1052.IsUnitaryDivisor
        try unfold Erdos1052.isUnitaryDivisor
        simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors,
          Nat.mem_properDivisors, Finset.mem_range, hn0, not_false_eq_true, and_true,
          hmul, hmul']
      all_goals
        try simp only [Finset.mem_Ico]
        try simp only [← Nat.dvd_iff_mod_eq_zero]
      all_goals
        by_cases hdvd : d ∣ n
        · have hdpos : 0 < d := hpos hdvd
          have hd0 : d ≠ 0 := Nat.ne_of_gt hdpos
          have hdle : d ≤ n := Nat.le_of_dvd hn.2 hdvd
          have hlt : d < n ↔ d ≠ n :=
            ⟨ne_of_lt, lt_of_le_of_ne hdle⟩
          simp [hdvd, hdpos, hd0, hdle, hlt, Nat.Coprime, Nat.gcd_comm] <;>
            first | tauto | omega
        · simp [hdvd, Nat.Coprime, Nat.gcd_comm] <;> tauto
    have hsum : (∑ d ∈ U.erase n, d) = n := by
      rw [hproper]
      exact hn.1
    calc
      _ = ∑ d ∈ U, d := L1_aux1 n hn0
      _ = ∑ d ∈ insert n (U.erase n), d := by rw [Finset.insert_erase hnU]
      _ = 2 * n := by
        rw [Finset.sum_insert (by simp : n ∉ U.erase n), hsum] <;> omega
  have hd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hmem2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, L1_aux3 n hn.2 htotal hperfect, hn0⟩
  have hpr : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hmem).1, hne⟩
  have hexp : ∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hprime, hne⟩ := hpr p hp
    have hsupp : p ∈ n.factorization.support := by
      simpa only [Nat.support_factorization] using (Finset.mem_erase.mp hp).2
    have hpos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
    have hpzero : (2 ^ n.factorization 2).factorization p = 0 := by
      first
      | simpa [Nat.prime_two.factorization_pow, hne, Ne.symm hne]
      | simpa [Nat.factorization_pow, Nat.prime_two.factorization, hne, Ne.symm hne]
    have heq : (n / 2 ^ n.factorization 2).factorization p = n.factorization p := by
      rw [Nat.factorization_div hd]
      first
      | change n.factorization p - (2 ^ n.factorization 2).factorization p =
          n.factorization p
        rw [hpzero, Nat.sub_zero]
      | simp only [Finsupp.tsub_apply, hpzero, Nat.sub_zero]
    have hle : n.factorization p ≤ 1 := by
      by_contra! h
      have hge : 2 ≤ (n / 2 ^ n.factorization 2).factorization p := by omega
      have hdiv : p ^ 2 ∣ n / 2 ^ n.factorization 2 :=
        (pow_dvd_pow p hge).trans (Nat.ordProj_dvd _ p)
      have hu : IsUnit p := hsq p (by simpa only [pow_two] using hdiv)
      exact hprime.ne_one (by simpa using hu)
    omega
  have hprod :
      (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors.erase 2, p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hexp p hp, pow_one]
  have hplus :
      (∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1)) =
        ∏ p ∈ n.primeFactors.erase 2, (p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hexp p hp, pow_one]
  have hsplit (f : ℕ → ℕ) :
      f 2 * (∏ p ∈ n.primeFactors.erase 2, f p) =
        ∏ p ∈ n.primeFactors, f p :=
    L1_aux2 n.primeFactors 2 hmem2 f
  have hdecomp :
      2 ^ n.factorization 2 * (∏ p ∈ n.primeFactors.erase 2, p) = n := by
    have he := (hsplit (fun p => p ^ n.factorization p)).trans htotal
    simpa only [hprod] using he
  have hodd : n / 2 ^ n.factorization 2 = ∏ p ∈ n.primeFactors.erase 2, p := by
    exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
      ((Nat.mul_div_cancel' hd).trans hdecomp.symm)
  refine ⟨hpr, hodd ▸ hsq, ?_⟩
  calc
    _ = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
      simpa only [hplus] using hsplit (fun p => p ^ n.factorization p + 1)
    _ = 2 * n := hperfect
    _ = 2 * (2 ^ n.factorization 2 * (∏ p ∈ n.primeFactors.erase 2, p)) :=
      congrArg (fun x : ℕ => 2 * x) hdecomp.symm
    _ = _ := by rw [pow_succ] <;> ac_rfl

theorem L2 : ∀ (m : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2) → Squarefree (∏ p ∈ S, p) → (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p) → ∀ (q : ℕ), q.Prime → q ≠ 2 → (((q ∣ 2 ^ m + 1) ∨ ∃ p ∈ S, q ∣ p + 1) → q ∈ S) ∧ (¬ q * q ∣ 2 ^ m + 1) ∧ (∀ p ∈ S, ¬ q * q ∣ p + 1) ∧ (∀ p ∈ S, ∀ r ∈ S, q ∣ p + 1 → q ∣ r + 1 → p = r) ∧ (q ∣ 2 ^ m + 1 → ∀ p ∈ S, ¬ q ∣ p + 1) := by
  intro m S hS hsq heq q hq hq2
  have hprime_eq (p : ℕ) (hp : p.Prime) (hd : q ∣ p) : q = p := by
    first
    | exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    | exact ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
    | exact?
  have hpow (k : ℕ) : ¬ q ∣ (2 : ℕ) ^ k := by
    induction k with
    | zero =>
        intro hd
        have h1 : q ∣ (1 : ℕ) := by simpa only [pow_zero] using hd
        exact hq.ne_one (Nat.dvd_one.mp h1)
    | succ k ih =>
        rw [pow_succ]
        intro hd
        rcases hq.dvd_mul.mp hd with hd | hd
        · exact ih hd
        · exact hq2 (hprime_eq 2 Nat.prime_two hd)
  have hmem (T : Finset ℕ) :
      (∀ p ∈ T, p.Prime) → q ∣ (∏ p ∈ T, p) → q ∈ T := by
    induction T using Finset.induction_on with
    | empty =>
        intro _ hd
        have h1 : q ∣ (1 : ℕ) := by simpa using hd
        exact (hq.ne_one (Nat.dvd_one.mp h1)).elim
    | @insert p T hp ih =>
        intro hT hd
        rw [Finset.prod_insert hp] at hd
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hpp : p.Prime := hT p (Finset.mem_insert_self p T)
          exact Finset.mem_insert.mpr (Or.inl (hprime_eq p hpp hd))
        · exact Finset.mem_insert.mpr
            (Or.inr (ih (fun r hr => hT r (Finset.mem_insert.mpr (Or.inr hr))) hd))
  have hnq : ¬ q * q ∣ (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) := by
    intro hd
    rw [heq] at hd
    have hqq : q ∣ q * q := ⟨q, rfl⟩
    have hP : q ∣ (∏ p ∈ S, p) :=
      (hq.dvd_mul.mp (hqq.trans hd)).resolve_left (hpow (m + 1))
    obtain ⟨k, hk⟩ := hP
    obtain ⟨l, hl⟩ := hd
    have hc : q * ((2 : ℕ) ^ (m + 1) * k) = q * (q * l) := calc
      _ = (2 : ℕ) ^ (m + 1) * (q * k) := by ac_rfl
      _ = (2 : ℕ) ^ (m + 1) * (∏ p ∈ S, p) := by rw [hk]
      _ = (q * q) * l := hl
      _ = _ := by rw [Nat.mul_assoc]
    have hc' : (2 : ℕ) ^ (m + 1) * k = q * l := by
      first
      | exact Nat.eq_of_mul_eq_mul_left hq.pos hc
      | exact Nat.mul_left_cancel hq.pos hc
      | exact?
    have hd' : q ∣ (2 : ℕ) ^ (m + 1) * k := ⟨l, hc'⟩
    have hdk : q ∣ k := (hq.dvd_mul.mp hd').resolve_left (hpow (m + 1))
    obtain ⟨t, ht⟩ := hdk
    have hbad : q * q ∣ (∏ p ∈ S, p) :=
      ⟨t, by rw [hk, ht, Nat.mul_assoc]⟩
    have hu : IsUnit q := by
      first
      | exact hsq q hbad
      | exact hsq q (by simpa only [pow_two] using hbad)
    apply hq.ne_one
    first
    | exact Nat.isUnit_iff.mp hu
    | exact Nat.dvd_one.mp (isUnit_iff_dvd_one.mp hu)
    | exact?
  have hsplit (T : Finset ℕ) (p : ℕ) (hp : p ∈ T) :
      (∏ i ∈ T, (i + 1)) = (p + 1) * (∏ i ∈ T.erase p, (i + 1)) := by
    have hp' : p ∉ T.erase p := by simp
    calc
      (∏ i ∈ T, (i + 1)) = ∏ i ∈ insert p (T.erase p), (i + 1) := by
        rw [Finset.insert_erase hp]
      _ = _ := by rw [Finset.prod_insert hp']
  have hfactor (p : ℕ) (hp : p ∈ S) : p + 1 ∣ (∏ i ∈ S, (i + 1)) :=
    ⟨_, hsplit S p hp⟩
  have hseed : 2 ^ m + 1 ∣ (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) := ⟨_, rfl⟩
  have hprod : (∏ p ∈ S, (p + 1)) ∣ (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) :=
    ⟨2 ^ m + 1, Nat.mul_comm _ _⟩
  refine ⟨?_, fun hd => hnq (hd.trans hseed),
    fun p hp hd => hnq (hd.trans ((hfactor p hp).trans hprod)), ?_, ?_⟩
  · intro hd
    have hd' : q ∣ (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) := by
      rcases hd with hd | ⟨p, hp, hd⟩
      · exact hd.trans hseed
      · exact hd.trans ((hfactor p hp).trans hprod)
    rw [heq] at hd'
    exact hmem S (fun p hp => (hS p hp).1)
      ((hq.dvd_mul.mp hd').resolve_left (hpow (m + 1)))
  · intro p hp r hr hqp hqr
    by_contra hne
    have hre : r ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hr⟩
    have hpair : (p + 1) * (r + 1) ∣ (∏ i ∈ S, (i + 1)) := by
      refine ⟨∏ i ∈ (S.erase p).erase r, (i + 1), ?_⟩
      rw [hsplit S p hp, hsplit (S.erase p) r hre, Nat.mul_assoc]
    exact hnq (((mul_dvd_mul hqp hqr).trans hpair).trans hprod)
  · intro hqa p hp hqp
    exact hnq ((mul_dvd_mul hqa hqp).trans
      (mul_dvd_mul (dvd_refl ((2 : ℕ) ^ m + 1)) (hfactor p hp)))

theorem L3 : ∀ (m : ℕ) (S : Finset ℕ), m % 4 = 2 → (∀ p ∈ S, p.Prime ∧ p ≠ 2) → Squarefree (∏ p ∈ S, p) → (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p) → 5 ∈ S ∧ (∀ p ∈ S, ¬ 5 ∣ p + 1) ∧ (∀ q ∈ S, ∀ p ∈ S, q ∣ p + 1 → 2 * q ≤ p + 1) ∧ (∀ p ∈ S, 7 ∣ p + 1 → 13 ∉ S → 223 ≤ p) ∧ (∀ p ∈ S, 13 ∣ p + 1 → 13 ∈ S → 103 ∉ S → 415 ≤ p) ∧ (∀ p ∈ S, 103 ∣ p + 1 → 823 ≤ p) ∧ (∀ p ∈ S, 127 ∣ p + 1 → 1015 ≤ p) := by
  intro m S hm hS hsq heq
  have hL := L2 m S hS hsq heq
  have hseed : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 4 * k + 2 := ⟨m / 4, by omega⟩
    have hpow : ((2 : ℕ) ^ 4) ^ k % 5 = 1 := by
      rw [Nat.pow_mod] <;> norm_num [one_pow]
    apply Nat.dvd_of_mod_eq_zero
    rw [hk, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, hpow] <;> norm_num
  have h5 := hL 5 (by decide) (by decide)
  have h3 := hL 3 (by decide) (by decide)
  have h7 := hL 7 (by decide) (by decide)
  have h13 := hL 13 (by decide) (by decide)
  have h5S : 5 ∈ S := h5.1 (Or.inl hseed)
  have h5none : ∀ p ∈ S, ¬ 5 ∣ p + 1 := h5.2.2.2.2 hseed
  have hnotPrime : ∀ n d : ℕ, 1 < d → d < n → d ∣ n → ¬ n.Prime := by
    intro n d hd hdn hdiv hn
    rcases (Nat.dvd_prime hn).mp hdiv with h | h <;> omega
  have hpmod3 : ∀ p ∈ S, p ≠ 3 → p ≠ 5 → p % 3 = 1 := by
    intro p hp hp3 hp5
    have hn0 : p % 3 ≠ 0 := by
      intro hz
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime (hS p hp).1).mp hd with h | h <;> omega
    have hn2 : p % 3 ≠ 2 := by
      intro hz
      have hd : 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact hp5 (h3.2.2.2.1 p hp 5 h5S hd (by norm_num))
    omega
  have hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r % 2 = 1 := by
    intro r hr hr2
    by_cases hz : r % 2 = 0
    · have hd : 2 ∣ r := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hr).mp hd with h | h <;> omega
    · omega
  have hfac : ∀ q p : ℕ, q.Prime → q ≠ 2 → p ∈ S → q ∣ p + 1 →
      ∃ k : ℕ, 0 < k ∧ p + 1 = 2 * q * k := by
    intro q p hq hq2 hp hd
    obtain ⟨j, hj⟩ := hd
    have hpmod : p % 2 = 1 := hodd p (hS p hp).1 (hS p hp).2
    have heven : (p + 1) % 2 = 0 := by omega
    have hjmod : j % 2 = 0 := by
      calc
        j % 2 = (q % 2 * (j % 2)) % 2 := by simp [hodd q hq hq2]
        _ = (q * j) % 2 := (Nat.mul_mod q j 2).symm
        _ = 0 := by rw [← hj, heven]
    have hje : j = 2 * (j / 2) := by omega
    have hf : p + 1 = 2 * q * (j / 2) := by
      calc
        p + 1 = q * j := hj
        _ = q * (2 * (j / 2)) := congrArg (fun x : ℕ => q * x) hje
        _ = 2 * q * (j / 2) := by ac_rfl
    refine ⟨j / 2, ?_, hf⟩
    by_contra hn
    have hz : j / 2 = 0 := by omega
    rw [hz, mul_zero] at hf
    omega
  have hstep : ∀ q p : ℕ, q.Prime → 7 ≤ q → q % 3 = 1 → p ∈ S →
      q ∣ p + 1 → ∃ k : ℕ, 0 < k ∧ p + 1 = 2 * q * k ∧ k % 3 = 1 := by
    intro q p hq hq7 hq3 hp hd
    obtain ⟨k, hk, hf⟩ := hfac q p hq (by omega) hp hd
    have hle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hd
    have hp3 : p % 3 = 1 := hpmod3 p hp (by omega) (by omega)
    have hmod : (p + 1) % 3 = 2 := by omega
    rw [hf, Nat.mul_mod (2 * q) k 3, Nat.mul_mod 2 q 3, hq3] at hmod
    change (2 * (k % 3)) % 3 = 2 at hmod
    exact ⟨k, hk, hf, by omega⟩
  refine ⟨h5S, h5none, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq p hp hd
    obtain ⟨k, hk, hf⟩ := hfac q p (hS q hq).1 (hS q hq).2 hp hd
    calc
      2 * q = (2 * q) * 1 := (mul_one _).symm
      _ ≤ (2 * q) * k := Nat.mul_le_mul_left _ (by omega)
      _ = p + 1 := hf.symm
  · intro p hp hd hn13
    by_contra hlt
    obtain ⟨k, hk, hf, hkmod⟩ := hstep 7 p (by decide) (by decide) (by decide) hp hd
    have hc : p = 13 ∨ p = 55 ∨ p = 97 ∨ p = 139 ∨ p = 181 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact hn13 hp
    · exact hnotPrime 55 5 (by norm_num) (by norm_num) ⟨11, by norm_num⟩ (hS 55 hp).1
    · exact h7.2.2.1 97 hp (by norm_num)
    · exact h5none 139 hp (by norm_num)
    · exact hn13 (h13.1 (Or.inr ⟨181, hp, by norm_num⟩))
  · intro p hp hd h13S hn103
    by_contra hlt
    obtain ⟨k, hk, hf, hkmod⟩ := hstep 13 p (by decide) (by decide) (by decide) hp hd
    have hc : p = 25 ∨ p = 103 ∨ p = 181 ∨ p = 259 ∨ p = 337 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact hnotPrime 25 5 (by norm_num) (by norm_num) ⟨5, by norm_num⟩ (hS 25 hp).1
    · exact hn103 hp
    · have hbad : (181 : ℕ) = 13 :=
        h7.2.2.2.1 181 hp 13 h13S (by norm_num) (by norm_num)
      omega
    · exact hnotPrime 259 7 (by norm_num) (by norm_num) ⟨37, by norm_num⟩ (hS 259 hp).1
    · exact h13.2.2.1 337 hp (by norm_num)
  · intro p hp hd
    by_contra hlt
    obtain ⟨k, hk, hf, hkmod⟩ := hstep 103 p (by decide) (by decide) (by decide) hp hd
    have hc : p = 205 := by omega
    subst p
    exact hnotPrime 205 5 (by norm_num) (by norm_num) ⟨41, by norm_num⟩ (hS 205 hp).1
  · intro p hp hd
    by_contra hlt
    obtain ⟨k, hk, hf, hkmod⟩ := hstep 127 p (by decide) (by decide) (by decide) hp hd
    have hc : p = 253 := by omega
    subst p
    exact hnotPrime 253 11 (by norm_num) (by norm_num) ⟨23, by norm_num⟩ (hS 253 hp).1

theorem L4 : ∀ (S T : Finset ℕ) (R : ℕ → ℕ → Prop) (W : ℕ → ℚ), T ⊆ S → 0 ∉ S → W 0 = 1 → (∀ q ∈ S, 1 ≤ W q) → (∀ q ∈ S, ((q : ℚ) + 1) / (q : ℚ) ≤ W q) → (∀ q ∈ S, ∀ p ∈ S, R q p → ((q : ℚ) + 1) / (q : ℚ) * W p ≤ W q) → (∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, R q p → R q r → p = r) → (∀ p ∈ S \ T, ∃ q ∈ S, R q p) → (∏ q ∈ S, (((q : ℚ) + 1) / (q : ℚ))) ≤ ∏ q ∈ T, W q := by
  classical
  intro S T R W hTS _h0 hW0 hW hbase hedge huniq hpred
  let A (q : ℕ) : ℚ := ((q : ℚ) + 1) / (q : ℚ)
  let s (q : ℕ) : ℕ :=
    if h : ∃ p ∈ S, R q p then Classical.choose h else 0
  have hs (q : ℕ) (h : ∃ p ∈ S, R q p) : s q ∈ S ∧ R q (s q) := by
    simpa only [s, dif_pos h] using (Classical.choose_spec h)
  have hs0 (q : ℕ) (h : ¬ ∃ p ∈ S, R q p) : s q = 0 := by
    simp only [s, dif_neg h]
  have hA (q : ℕ) : 0 ≤ A q := by
    dsimp [A]
    exact div_nonneg (by positivity) (by positivity)
  have hWs (q : ℕ) : 1 ≤ W (s q) := by
    by_cases h : ∃ p ∈ S, R q p
    · exact hW (s q) (hs q h).1
    · simp [hs0 q h, hW0]
  have hlocal (q : ℕ) (hq : q ∈ S) : A q * W (s q) ≤ W q := by
    by_cases h : ∃ p ∈ S, R q p
    · exact hedge q hq (s q) (hs q h).1 (hs q h).2
    · simpa only [hs0 q h, hW0, mul_one] using (hbase q hq)
  have hmul :
      (∏ q ∈ S, A q) * (∏ q ∈ S, W (s q)) ≤ ∏ q ∈ S, W q := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod
      (fun q _ => mul_nonneg (hA q) (le_trans zero_le_one (hWs q))) hlocal
  let D : Finset ℕ := S \ T
  let g (p : ℕ) : ℕ :=
    if hp : p ∈ D then Classical.choose (hpred p hp) else 0
  have hg (p : ℕ) (hp : p ∈ D) : g p ∈ S ∧ R (g p) p := by
    simpa only [g, dif_pos hp] using (Classical.choose_spec (hpred p hp))
  have hsg (p : ℕ) (hp : p ∈ D) : s (g p) = p := by
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have h : ∃ r ∈ S, R (g p) r := ⟨p, hpS, (hg p hp).2⟩
    exact huniq (g p) (hg p hp).1 (s (g p)) (hs (g p) h).1 p hpS
      (hs (g p) h).2 (hg p hp).2
  have hsub : D.image g ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (hg p hp).1
  have himage : (∏ q ∈ D.image g, W (s q)) = ∏ p ∈ D, W p := by
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro p hp
      rw [hsg p hp]
    · intro p hp r hr h
      exact (hsg p hp).symm.trans ((congrArg s h).trans (hsg r hr))
  have honeprod (U : Finset ℕ) (f : ℕ → ℚ)
      (hf : ∀ i ∈ U, 1 ≤ f i) : 1 ≤ ∏ i ∈ U, f i := by
    have h : (∏ i ∈ U, (1 : ℚ)) ≤ ∏ i ∈ U, f i :=
      Finset.prod_le_prod (fun _ _ => zero_le_one) hf
    simpa using h
  have hsplit (U : Finset ℕ) (hU : U ⊆ S) (f : ℕ → ℚ) :
      (∏ i ∈ S \ U, f i) * (∏ i ∈ U, f i) = ∏ i ∈ S, f i := by
    first
    | exact Finset.prod_sdiff hU
    | simpa only [mul_comm] using (Finset.prod_sdiff (f := f) hU)
  have hcompare : (∏ p ∈ D, W p) ≤ ∏ q ∈ S, W (s q) := by
    rw [← himage, ← hsplit (D.image g) hsub (fun q => W (s q))]
    have h₁ := honeprod (S \ D.image g) (fun q => W (s q)) (fun q _ => hWs q)
    have h₂ := honeprod (D.image g) (fun q => W (s q)) (fun q _ => hWs q)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (le_trans zero_le_one h₂)
  have hprodA : 0 ≤ ∏ q ∈ S, A q :=
    Finset.prod_nonneg (fun q _ => hA q)
  have hDpos : 0 < ∏ p ∈ D, W p :=
    lt_of_lt_of_le zero_lt_one
      (honeprod D W (fun p hp => hW p (Finset.mem_sdiff.mp hp).1))
  have hcancel :
      (∏ q ∈ S, A q) * (∏ p ∈ D, W p) ≤
        (∏ q ∈ T, W q) * (∏ p ∈ D, W p) := by
    calc
      _ ≤ (∏ q ∈ S, A q) * (∏ q ∈ S, W (s q)) :=
        mul_le_mul_of_nonneg_left hcompare hprodA
      _ ≤ ∏ q ∈ S, W q := hmul
      _ = _ := (hsplit T hTS W).symm.trans (mul_comm _ _)
  change (∏ q ∈ S, A q) ≤ ∏ q ∈ T, W q
  exact le_of_not_gt (fun h => (not_lt_of_ge hcancel) (mul_lt_mul_of_pos_right h hDpos))

theorem L5 : ∀ (U : Finset ℕ), (∀ p ∈ U, ∃ k : ℕ, 17 ≤ k ∧ p + 1 = 2 ^ k) → (∏ p ∈ U, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ (32768 : ℚ) / 32767 := by
  classical
  intro U hU
  have h' : ∀ p : ℕ, ∃ k : ℕ, p ∈ U → 17 ≤ k ∧ p + 1 = 2 ^ k := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨k, hk⟩ := hU p hp
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose k hk using h'
  let j : ℕ → ℕ := fun p => k p - 17
  let K := U.image j
  let x : ℕ → ℚ := fun i => (1 / 2 : ℚ) ^ i / 65536
  have hj (p : ℕ) (hp : p ∈ U) : k p = 17 + j p := by
    have hkp := (hk p hp).1
    dsimp [j]
    omega
  have hinj : Set.InjOn j (↑U : Set ℕ) := by
    intro p hp r hr e
    change p ∈ U at hp
    change r ∈ U at hr
    have hkr : k p = k r := by rw [hj p hp, hj r hr, e]
    have he : p + 1 = r + 1 := by
      calc
        p + 1 = 2 ^ k p := (hk p hp).2
        _ = 2 ^ k r := by rw [hkr]
        _ = r + 1 := (hk r hr).2.symm
    omega
  have hfactor (p : ℕ) (hp : p ∈ U) :
      ((p : ℚ) + 1) / ((p : ℚ) - 1) = (1 - x (j p))⁻¹ := by
    have hpq : (p : ℚ) + 1 = (2 : ℚ) ^ k p := by
      exact_mod_cast (hk p hp).2
    have hscaled : x (j p) * ((p : ℚ) + 1) = 2 := by
      rw [hpq, hj p hp, pow_add]
      change (1 / 2 : ℚ) ^ (j p) / 65536 * (2 ^ 17 * 2 ^ (j p)) = 2
      calc
        _ = ((2 : ℚ) ^ 17 / 65536) *
            ((1 / 2 : ℚ) ^ (j p) * (2 : ℚ) ^ (j p)) := by ring
        _ = 2 := by
          rw [← mul_pow]
          norm_num
    have hpos : 0 < (p : ℚ) + 1 := by positivity
    have heq : 1 - x (j p) = ((p : ℚ) - 1) / ((p : ℚ) + 1) := by
      apply (eq_div_iff (ne_of_gt hpos)).2
      rw [sub_mul, one_mul, hscaled]
      ring
    rw [heq, inv_div]
  have hx0 (i : ℕ) : 0 ≤ x i := by
    dsimp [x]
    positivity
  have hx1 (i : ℕ) : x i ≤ 1 := by
    have hi : (1 / 2 : ℚ) ^ i ≤ 1 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ]
        linarith only [ih]
    dsimp [x]
    linarith only [hi]
  have hgeom (N : ℕ) :
      (∑ i ∈ Finset.range N, (1 / 2 : ℚ) ^ i) =
        2 - 2 * (1 / 2 : ℚ) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  let N := K.sup id + 1
  have hsub : K ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hsum : (∑ i ∈ K, x i) ≤ (1 : ℚ) / 32768 := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hx0 i)
      _ = (2 - 2 * (1 / 2 : ℚ) ^ N) / 65536 := by
        dsimp only [x]
        rw [← Finset.sum_div, hgeom]
      _ ≤ _ := by
        have hpow : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ N := by positivity
        linarith only [hpow]
  have hprod (A : Finset ℕ) :
      1 - (∑ i ∈ A, x i) ≤ ∏ i ∈ A, (1 - x i) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have ha : 0 ≤ ∑ r ∈ A, x r := Finset.sum_nonneg (fun r _ => hx0 r)
      calc
        1 - (x i + ∑ r ∈ A, x r) ≤ (1 - x i) * (1 - ∑ r ∈ A, x r) := by
          nlinarith only [mul_nonneg (hx0 i) ha]
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx1 i))
  have hlower : (32767 : ℚ) / 32768 ≤ ∏ i ∈ K, (1 - x i) := by
    calc
      _ ≤ 1 - ∑ i ∈ K, x i := by linarith only [hsum]
      _ ≤ _ := hprod K
  calc
    (∏ p ∈ U, (((p : ℚ) + 1) / ((p : ℚ) - 1))) =
        ∏ p ∈ U, (1 - x (j p))⁻¹ := by
      exact Finset.prod_congr rfl hfactor
    _ = ∏ i ∈ K, (1 - x i)⁻¹ := by
      dsimp only [K]
      rw [Finset.prod_image]
      exact hinj
    _ = 1 / (∏ i ∈ K, (1 - x i)) := by
      simp only [one_div, Finset.prod_inv_distrib]
    _ ≤ 1 / ((32767 : ℚ) / 32768) :=
      one_div_le_one_div_of_le (by norm_num) hlower
    _ = _ := by norm_num

theorem L6_aux1 (p d e : ℕ) (hp : p.Prime) (hd : 1 < d)
    (hlt : d < p) (he : p = d * e) : False := by
  have hdiv : d ∣ p := ⟨e, he⟩
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

theorem L6_aux2 (p k : ℕ) (hp : p.Prime) (he : p + 1 = 2 ^ k)
    (hk : k < 17) : p ∈ ({3, 7, 31, 127} : Finset ℕ) ∨ p = 8191 := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases k <;> norm_num at he
  · omega
  · omega
  · simp [show p = 3 by omega]
  · simp [show p = 7 by omega]
  · exact (L6_aux1 p 3 5 hp (by decide) (by omega) (by omega)).elim
  · simp [show p = 31 by omega]
  · exact (L6_aux1 p 3 21 hp (by decide) (by omega) (by omega)).elim
  · simp [show p = 127 by omega]
  · exact (L6_aux1 p 3 85 hp (by decide) (by omega) (by omega)).elim
  · exact (L6_aux1 p 7 73 hp (by decide) (by omega) (by omega)).elim
  · exact (L6_aux1 p 3 341 hp (by decide) (by omega) (by omega)).elim
  · exact (L6_aux1 p 23 89 hp (by decide) (by omega) (by omega)).elim
  · exact (L6_aux1 p 3 1365 hp (by decide) (by omega) (by omega)).elim
  · exact Or.inr (by omega)
  · exact (L6_aux1 p 3 5461 hp (by decide) (by omega) (by omega)).elim
  · exact (L6_aux1 p 7 4681 hp (by decide) (by omega) (by omega)).elim
  · exact (L6_aux1 p 3 21845 hp (by decide) (by omega) (by omega)).elim

theorem L6 : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ ∃ k : ℕ, p + 1 = 2 ^ k) → (∏ p ∈ T \ ({3, 7, 31, 127} : Finset ℕ), (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ ((4096 : ℚ) / 4095) * ((32768 : ℚ) / 32767) := by
  intro T hT
  let U := T \ ({3, 7, 31, 127} : Finset ℕ)
  let f : ℕ → ℚ := fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1)
  change (∏ p ∈ U, f p) ≤ _
  have hlarge : ∀ p ∈ U, p ≠ 8191 → ∃ k : ℕ, 17 ≤ k ∧ p + 1 = 2 ^ k := by
    intro p hp hne
    have hmem : p ∈ T ∧ p ∉ ({3, 7, 31, 127} : Finset ℕ) :=
      Finset.mem_sdiff.mp hp
    obtain ⟨hprime, k, he⟩ := hT p hmem.1
    refine ⟨k, ?_, he⟩
    by_contra h
    rcases L6_aux2 p k hprime he (by omega) with hs | he'
    · exact hmem.2 hs
    · exact hne he'
  by_cases ha : 8191 ∈ U
  · have hbound : (∏ p ∈ U.erase 8191, f p) ≤ (32768 : ℚ) / 32767 :=
      L5 (U.erase 8191) (fun p hp =>
        hlarge p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
    have hf : f 8191 = (4096 : ℚ) / 4095 := by norm_num [f]
    rw [← Finset.mul_prod_erase U f ha, hf]
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)
  · have hbound : (∏ p ∈ U, f p) ≤ (32768 : ℚ) / 32767 :=
      L5 U (fun p hp => hlarge p hp (by
        intro he
        subst p
        exact ha hp))
    exact hbound.trans (by norm_num)

theorem L7 : ∀ (m : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p) → 3 ∈ S → 5 ∈ S → let A : ℚ := ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)); ((2 : ℚ)^m + 1) * A = (2 : ℚ)^(m + 1) ∧ (7 ∈ S → 13 ∈ S → 31 ∉ S) ∧ (7 ∈ S → 13 ∈ S → 103 ∈ S → 127 ∉ S) := by
  intro m S hprime hEq h3 h5
  let f : ℕ → ℚ := fun p => ((p : ℚ) + 1) / (p : ℚ)
  have hp_pos (p : ℕ) (hp : p ∈ S) : (0 : ℚ) < (p : ℚ) := by
    exact_mod_cast (hprime p hp).pos
  have hd : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => hp_pos p hp
  have hQ :
      ((2 : ℚ)^m + 1) * (∏ p ∈ S, ((p : ℚ) + 1)) =
        (2 : ℚ)^(m + 1) * (∏ p ∈ S, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℚ)) hEq
  have hA : ((2 : ℚ)^m + 1) * (∏ p ∈ S, f p) = (2 : ℚ)^(m + 1) := by
    dsimp only [f]
    rw [Finset.prod_div_distrib]
    have h := (div_eq_iff (ne_of_gt hd)).2 hQ
    simpa only [div_eq_mul_inv, mul_assoc] using h
  have hb : (0 : ℚ) < (2 : ℚ)^m + 1 := by positivity
  have hlt : (∏ p ∈ S, f p) < (2 : ℚ) := by
    by_contra hn
    have hge : (2 : ℚ) ≤ ∏ p ∈ S, f p := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hb)
    rw [hA, pow_succ] at hmul
    linarith
  have hf (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    change (1 : ℚ) ≤ ((p : ℚ) + 1) / (p : ℚ)
    exact (le_div_iff₀ (hp_pos p hp)).2 (by linarith)
  have hprod_one (U : Finset ℕ) (hU : U ⊆ S) :
      (1 : ℚ) ≤ ∏ p ∈ U, f p := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      have haS : a ∈ S := hU (show a ∈ insert a U by simp)
      have hUS : U ⊆ S := by
        intro p hp
        exact hU (show p ∈ insert a U by simp [hp])
      have htail : (1 : ℚ) ≤ ∏ p ∈ U, f p := ih hUS
      rw [Finset.prod_insert ha]
      calc
        (1 : ℚ) ≤ ∏ p ∈ U, f p := htail
        _ = 1 * (∏ p ∈ U, f p) := by simp
        _ ≤ f a * (∏ p ∈ U, f p) :=
          mul_le_mul_of_nonneg_right (hf a haS) (le_trans zero_le_one htail)
  have hsubprod (T : Finset ℕ) (hT : T ⊆ S) :
      (∏ p ∈ T, f p) ≤ ∏ p ∈ S, f p := by
    have hD : S \ T ⊆ S := by
      intro p hp
      exact (Finset.mem_sdiff.mp hp).1
    calc
      (∏ p ∈ T, f p) = 1 * (∏ p ∈ T, f p) := by simp
      _ ≤ (∏ p ∈ S \ T, f p) * (∏ p ∈ T, f p) :=
        mul_le_mul_of_nonneg_right (hprod_one _ hD)
          (le_trans zero_le_one (hprod_one T hT))
      _ = ∏ p ∈ S, f p := by
        apply Finset.prod_sdiff
        exact hT
  refine ⟨hA, ?_, ?_⟩
  · intro h7 h13 h31
    have hT : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h31
    have hbig : (2 : ℚ) < ∏ p ∈ ({3, 5, 7, 13, 31} : Finset ℕ), f p := by
      norm_num [f, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]
    exact (not_lt_of_ge (hsubprod _ hT)) (hlt.trans hbig)
  · intro h7 h13 h103 h127
    have hT : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h13
      · exact h103
      · exact h127
    have hbig : (2 : ℚ) < ∏ p ∈ ({3, 5, 7, 13, 103, 127} : Finset ℕ), f p := by
      norm_num [f, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]
    exact (not_lt_of_ge (hsubprod _ hT)) (hlt.trans hbig)

theorem L8 : ∀ (m : ℕ) (S : Finset ℕ), m % 4 = 2 → (∀ p ∈ S, p.Prime ∧ p ≠ 2) → Squarefree (∏ p ∈ S, p) → (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) = 2 ^ (m + 1) * (∏ p ∈ S, p) → ∃ W : ℕ → ℚ, W 0 = 1 ∧ W 3 = 8 / 5 ∧ W 31 = 32 / 30 ∧ W 127 = (128 / 127) * (1016 / 1014) ∧ W 7 = (if 13 ∈ S then (16 / 13) * (if 103 ∈ S then (104 / 103) * (824 / 822) else 416 / 414) else (8 / 7) * (224 / 222)) ∧ (∀ q ∈ S, 1 ≤ W q ∧ ((q : ℚ) + 1) / (q : ℚ) ≤ W q ∧ W q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) ∧ (∀ q ∈ S, ∀ p ∈ S, q ∣ p + 1 → ((q : ℚ) + 1) / (q : ℚ) * W p ≤ W q) := by
  intro m S hm hpr hsf heq
  rcases L3 m S hm hpr hsf heq with
    ⟨h5, h5no, hlarge, h7min, h13min, h103min, h127min⟩
  have huniq (q : ℕ) (hq : q ∈ S) :
      ∀ p ∈ S, ∀ r ∈ S, q ∣ p + 1 → q ∣ r + 1 → p = r :=
    (L2 m S hpr hsf heq q (hpr q hq).1 (hpr q hq).2).2.2.2.1

  let f : ℕ → ℚ := fun q => ((q : ℚ) + 1) / (q : ℚ)
  let P : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let W : ℕ → ℚ := fun q =>
    if q = 0 then 1
    else if q = 3 then 8 / 5
    else if q = 5 then 6 / 5
    else if q = 7 then
      if 13 ∈ S then
        (16 / 13) * (if 103 ∈ S then (104 / 103) * (824 / 822) else 416 / 414)
      else (8 / 7) * (224 / 222)
    else if q = 13 then
      (14 / 13) * (if 103 ∈ S then (104 / 103) * (824 / 822) else 416 / 414)
    else if q = 103 then (104 / 103) * (824 / 822)
    else if q = 127 then (128 / 127) * (1016 / 1014)
    else P q

  have hW0 : W 0 = 1 := by norm_num [W]
  have hW3 : W 3 = 8 / 5 := by norm_num [W]
  have hW5 : W 5 = 6 / 5 := by norm_num [W]
  have hW7 : W 7 =
      (if 13 ∈ S then
        (16 / 13) * (if 103 ∈ S then (104 / 103) * (824 / 822) else 416 / 414)
      else (8 / 7) * (224 / 222)) := by
    norm_num [W]
  have hW13 : W 13 =
      (14 / 13) * (if 103 ∈ S then (104 / 103) * (824 / 822) else 416 / 414) := by
    norm_num [W]
  have hW31 : W 31 = 32 / 30 := by norm_num [W, P]
  have hW103 : W 103 = (104 / 103) * (824 / 822) := by norm_num [W]
  have hW127 : W 127 = (128 / 127) * (1016 / 1014) := by norm_num [W]
  have hWother (q : ℕ) (h0 : q ≠ 0) (h3 : q ≠ 3) (h5' : q ≠ 5)
      (h7 : q ≠ 7) (h13 : q ≠ 13) (h103 : q ≠ 103) (h127 : q ≠ 127) :
      W q = P q := by
    simp [W, h0, h3, h5', h7, h13, h103, h127]

  have hbounds : ∀ q ∈ S, 1 ≤ W q ∧ f q ≤ W q ∧ W q ≤ P q := by
    intro q hq
    have hq2 : 2 ≤ q := (hpr q hq).1.two_le
    by_cases hq3 : q = 3
    · subst q
      norm_num [f, P, hW3]
    by_cases hq5 : q = 5
    · subst q
      norm_num [f, P, hW5]
    by_cases hq7 : q = 7
    · subst q
      by_cases h13 : 13 ∈ S <;> by_cases h103 : 103 ∈ S <;>
        norm_num [f, P, hW7, h13, h103]
    by_cases hq13 : q = 13
    · subst q
      by_cases h103 : 103 ∈ S <;> norm_num [f, P, hW13, h103]
    by_cases hq103 : q = 103
    · subst q
      norm_num [f, P, hW103]
    by_cases hq127 : q = 127
    · subst q
      norm_num [f, P, hW127]
    rw [hWother q (by omega) hq3 hq5 hq7 hq13 hq103 hq127]
    have hqQ : (1 : ℚ) < (q : ℚ) := by
      exact_mod_cast (show 1 < q by omega)
    have hden : 0 < (q : ℚ) - 1 := sub_pos.mpr hqQ
    have hpos : 0 < (q : ℚ) := by linarith
    refine ⟨?_, ?_, le_rfl⟩
    · dsimp [P]
      apply (le_div_iff₀ hden).2
      linarith
    · dsimp [f, P]
      apply (div_le_div_iff₀ hpos hden).2
      nlinarith

  have hPmono (a b : ℕ) (ha : 1 < a) (hab : a ≤ b) : P b ≤ P a := by
    have haQ : (1 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
    have hbQ : (1 : ℚ) < (b : ℚ) := haQ.trans_le habQ
    dsimp [P]
    apply (div_le_div_iff₀ (sub_pos.mpr hbQ) (sub_pos.mpr haQ)).2
    nlinarith

  have hedge (q p a : ℕ) (hp : p ∈ S) (ha : 1 < a) (hap : a ≤ p)
      (hqa : f q * P a ≤ W q) : f q * W p ≤ W q := by
    have hpbound : W p ≤ P a :=
      (hbounds p hp).2.2.trans (hPmono a p ha hap)
    have hf : 0 ≤ f q := by
      dsimp [f]
      exact div_nonneg (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hpbound hf).trans hqa

  have hcancel (q : ℕ) (hq : 1 < q) : f q * P (2 * q - 1) = P q := by
    have hn : 1 ≤ 2 * q := by omega
    have hc : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
      rw [Nat.cast_sub hn] <;> push_cast <;> rfl
    have hqQ : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    have h0 : (q : ℚ) ≠ 0 := by linarith
    have h1 : (q : ℚ) - 1 ≠ 0 := by linarith
    have h2 : 2 * (q : ℚ) - 1 - 1 ≠ 0 := by linarith
    have hratio :
        (2 * (q : ℚ) - 1 + 1) / (2 * (q : ℚ) - 1 - 1) =
          (q : ℚ) / ((q : ℚ) - 1) := by
      apply (div_eq_div_iff h2 h1).2
      ring
    dsimp only [f, P]
    rw [hc, hratio]
    field_simp [h0, h1] <;> ring

  refine ⟨W, hW0, hW3, hW31, hW127, hW7, hbounds, ?_⟩
  intro q hq p hp hd
  change f q * W p ≤ W q
  have hq2 : 2 ≤ q := (hpr q hq).1.two_le
  by_cases hq3 : q = 3
  · subst q
    have hp5 : p = 5 := huniq 3 hq p hp 5 h5 hd (by decide)
    subst p
    norm_num [f, hW3, hW5]
  by_cases hq5 : q = 5
  · subst q
    exact (h5no p hp hd).elim
  by_cases hq7 : q = 7
  · subst q
    by_cases h13 : 13 ∈ S
    · have hp13 : p = 13 := huniq 7 hq p hp 13 h13 hd (by decide)
      subst p
      by_cases h103 : 103 ∈ S <;> norm_num [f, hW7, hW13, h13, h103]
    · refine hedge 7 p 223 hp (by decide) (h7min p hp hd h13) ?_
      norm_num [f, P, hW7, h13]
  by_cases hq13 : q = 13
  · subst q
    by_cases h103 : 103 ∈ S
    · have hp103 : p = 103 := huniq 13 hq p hp 103 h103 hd (by decide)
      subst p
      norm_num [f, hW13, hW103, h103]
    · refine hedge 13 p 415 hp (by decide) (h13min p hp hd hq h103) ?_
      norm_num [f, P, hW13, h103]
  by_cases hq103 : q = 103
  · subst q
    refine hedge 103 p 823 hp (by decide) (h103min p hp hd) ?_
    norm_num [f, P, hW103]
  by_cases hq127 : q = 127
  · subst q
    refine hedge 127 p 1015 hp (by decide) (h127min p hp hd) ?_
    norm_num [f, P, hW127]
  have hap : 2 * q - 1 ≤ p := by
    have hle := hlarge q hq p hp hd
    omega
  refine hedge q p (2 * q - 1) hp (by omega) hap ?_
  rw [hcancel q (by omega), hWother q (by omega) hq3 hq5 hq7 hq13 hq103 hq127] <;>
    exact le_rfl

theorem L9_aux1 (A B : Finset ℕ) (h : A ⊆ B) (W : ℕ → ℚ) :
    (∏ p ∈ A, W p) * (∏ p ∈ B \ A, W p) = ∏ p ∈ B, W p := by
  have hd : Disjoint A (B \ A) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hpa
    exact (Finset.mem_sdiff.mp hpa).2 hp
  have hu : A ∪ (B \ A) = B := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hp | hp)
      · exact h hp
      · exact hp.1
    · intro hp
      by_cases ha : p ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨hp, ha⟩
  calc
    (∏ p ∈ A, W p) * (∏ p ∈ B \ A, W p) =
        ∏ p ∈ A ∪ (B \ A), W p := by rw [Finset.prod_union hd]
    _ = ∏ p ∈ B, W p := by rw [hu]

theorem L9 : ∀ (S T : Finset ℕ) (W : ℕ → ℚ), T ⊆ S → (∀ p ∈ T, p.Prime ∧ ∃ k : ℕ, p + 1 = 2 ^ k) → (∀ p ∈ T, 1 ≤ W p ∧ W p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) → W 3 = 8 / 5 → W 31 = 32 / 30 → W 127 = (128 / 127) * (1016 / 1014) → W 7 = (if 13 ∈ S then (16 / 13) * (if 103 ∈ S then (104 / 103) * (824 / 822) else 416 / 414) else (8 / 7) * (224 / 222)) → (7 ∈ S → 13 ∈ S → 31 ∉ S) → (7 ∈ S → 13 ∈ S → 103 ∈ S → 127 ∉ S) → ((16385 : ℚ) / 16384) * (∏ p ∈ T, W p) < 2 := by
  intro S T W hTS hprime hW h3 h31 h127 h7 hex31 hex127
  let E : Finset ℕ := {3, 7, 31, 127}
  let B : ℚ := (4096 / 4095) * (32768 / 32767)
  have hD : (∏ p ∈ T \ E, W p) ≤ B := by
    calc
      (∏ p ∈ T \ E, W p) ≤
          ∏ p ∈ T \ E, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact zero_le_one.trans (hW p (Finset.mem_sdiff.mp hp).1).1
        · intro p hp
          exact (hW p (Finset.mem_sdiff.mp hp).1).2
      _ ≤ B := L6 T hprime
  have hD0 : 0 ≤ ∏ p ∈ T \ E, W p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (hW p (Finset.mem_sdiff.mp hp).1).1
  have hsplit : (∏ p ∈ T, W p) =
      (∏ p ∈ T ∩ E, W p) * (∏ p ∈ T \ E, W p) := by
    have hs : T \ (T ∩ E) = T \ E := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← hs]
    exact (L9_aux1 (T ∩ E) T (fun _ hp => (Finset.mem_inter.mp hp).1) W).symm
  have hfinish (U : Finset ℕ) (hIU : T ∩ E ⊆ U)
      (hU : ∀ p ∈ U, 1 ≤ W p)
      (hnum : ((16385 : ℚ) / 16384) * ((∏ p ∈ U, W p) * B) < 2) :
      ((16385 : ℚ) / 16384) * (∏ p ∈ T, W p) < 2 := by
    have hrest : 1 ≤ ∏ p ∈ U \ (T ∩ E), W p := by
      calc
        (1 : ℚ) = ∏ p ∈ U \ (T ∩ E), (1 : ℚ) := by simp
        _ ≤ ∏ p ∈ U \ (T ∩ E), W p := by
          apply Finset.prod_le_prod
          · intro p hp
            exact zero_le_one
          · intro p hp
            exact hU p (Finset.mem_sdiff.mp hp).1
    have hI0 : 0 ≤ ∏ p ∈ T ∩ E, W p := by
      apply Finset.prod_nonneg
      intro p hp
      exact zero_le_one.trans (hU p (hIU hp))
    have hU0 : 0 ≤ ∏ p ∈ U, W p := by
      apply Finset.prod_nonneg
      intro p hp
      exact zero_le_one.trans (hU p hp)
    have hI : (∏ p ∈ T ∩ E, W p) ≤ ∏ p ∈ U, W p := by
      calc
        (∏ p ∈ T ∩ E, W p) = (∏ p ∈ T ∩ E, W p) * 1 := (mul_one _).symm
        _ ≤ (∏ p ∈ T ∩ E, W p) * (∏ p ∈ U \ (T ∩ E), W p) :=
          mul_le_mul_of_nonneg_left hrest hI0
        _ = ∏ p ∈ U, W p := L9_aux1 (T ∩ E) U hIU W
    rw [hsplit]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul hI hD hD0 hU0) (by norm_num)) hnum
  by_cases h7S : 7 ∈ S
  · by_cases h13S : 13 ∈ S
    · have h31S := hex31 h7S h13S
      by_cases h103S : 103 ∈ S
      · have h127S := hex127 h7S h13S h103S
        have h7v : W 7 = (16 / 13) * ((104 / 103) * (824 / 822)) := by
          simpa only [if_pos h13S, if_pos h103S] using h7
        refine hfinish {3, 7} ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpT, hpE⟩ := Finset.mem_inter.mp hp
          have hp31 : p ≠ 31 := fun he => h31S (he ▸ hTS hpT)
          have hp127 : p ≠ 127 := fun he => h127S (he ▸ hTS hpT)
          simpa only [E, Finset.mem_insert, Finset.mem_singleton, hp31, hp127,
            or_false] using hpE
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> norm_num [h3, h7v]
        · simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton,
            B, h3, h7v] <;> norm_num
      · have h7v : W 7 = (16 / 13) * (416 / 414) := by
          simpa only [if_pos h13S, if_neg h103S] using h7
        refine hfinish {3, 7, 127} ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpT, hpE⟩ := Finset.mem_inter.mp hp
          have hp31 : p ≠ 31 := fun he => h31S (he ▸ hTS hpT)
          simpa only [E, Finset.mem_insert, Finset.mem_singleton, hp31,
            false_or] using hpE
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num [h3, h7v, h127]
        · simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton,
            B, h3, h7v, h127] <;> norm_num
    · have h7v : W 7 = (8 / 7) * (224 / 222) := by
        simpa only [if_neg h13S] using h7
      refine hfinish {3, 7, 31, 127} ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_inter.mp hp).2
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> norm_num [h3, h7v, h31, h127]
      · simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton,
          B, h3, h7v, h31, h127] <;> norm_num
  · refine hfinish {3, 31, 127} ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpT, hpE⟩ := Finset.mem_inter.mp hp
      have hp7 : p ≠ 7 := fun he => h7S (he ▸ hTS hpT)
      simpa only [E, Finset.mem_insert, Finset.mem_singleton, hp7,
        false_or] using hpE
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [h3, h31, h127]
    · simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton,
        B, h3, h31, h127] <;> norm_num

theorem L10 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → Squarefree (n / 2 ^ n.factorization 2) → n.factorization 2 % 4 = 2 → 3 ∣ n → n.factorization 2 ≤ 6 := by
  classical
  intro n hn hsq hm h3n
  let m := n.factorization 2
  let S := n.primeFactors.erase 2
  change m % 4 = 2 at hm
  change m ≤ 6
  have hdata :
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ Squarefree (∏ p ∈ S, p) ∧
        (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) =
          2 ^ (m + 1) * (∏ p ∈ S, p) :=
    L1 n hn hsq
  obtain ⟨hprime, hsf, heq⟩ := hdata
  have hdiv := L2 m S hprime hsf heq
  by_contra hle
  have hcases : m = 10 ∨ 14 ≤ m := by omega
  rcases hcases with hm10 | hm14
  · apply (hdiv 5 (by decide) (by decide)).2.1
    rw [hm10]
    decide
  · have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
    have h3S : 3 ∈ S := by
      change 3 ∈ n.primeFactors.erase 2
      exact Finset.mem_erase.mpr
        ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h3n, hn0⟩⟩
    have h5S : 5 ∈ S := (L3 m S hm hprime hsf heq).1
    let A : ℚ := ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))
    obtain ⟨hA, h31, h127⟩ :=
      L7 m S (fun p hp => (hprime p hp).1) heq h3S h5S
    change ((2 : ℚ) ^ m + 1) * A = (2 : ℚ) ^ (m + 1) at hA
    obtain ⟨W, hW0, hW3, hW31, hW127, hW7, hW, hWrel⟩ :=
      L8 m S hm hprime hsf heq
    let T := S.filter (fun p => ¬ ∃ q ∈ S, q ∣ p + 1)
    have hTmem (p : ℕ) : p ∈ T ↔ p ∈ S ∧ ¬ (∃ q ∈ S, q ∣ p + 1) := by
      simp only [T, Finset.mem_filter]
    have hTS : T ⊆ S := fun {p} hp => ((hTmem p).mp hp).1
    have hTpow : ∀ p ∈ T, p.Prime ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
      intro p hp
      obtain ⟨hpS, hno⟩ := (hTmem p).mp hp
      refine ⟨(hprime p hpS).1, ?_⟩
      have hpne : p + 1 ≠ 0 := by omega
      have hpgt : 1 < p + 1 := by
        have hp2 := (hprime p hpS).1.two_le
        omega
      have hq2 : ∀ q ∈ (p + 1).primeFactors, q = 2 := by
        intro q hq
        obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        by_contra hne
        have hqS : q ∈ S := (hdiv q hqp hne).1 (Or.inr ⟨p, hpS, hqd⟩)
        exact hno ⟨q, hqS, hqd⟩
      have hprod :
          (∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q) = p + 1 := by
        first
        | exact Nat.prod_factorization_pow_eq_self hpne
        | simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hpne
        | simpa only [Finsupp.prod, Nat.support_factorization] using
            Nat.prod_factorization_pow_eq_self hpne
      have h2 : 2 ∈ (p + 1).primeFactors := by
        by_contra hnot
        have hempty : (p + 1).primeFactors = ∅ := by
          ext q
          constructor
          · intro hq
            have he := hq2 q hq
            subst q
            exact (hnot hq).elim
          · simp
        rw [hempty, Finset.prod_empty] at hprod
        omega
      have hsingle : (p + 1).primeFactors = {2} := by
        ext q
        rw [Finset.mem_singleton]
        constructor
        · exact hq2 q
        · rintro rfl
          exact h2
      rw [hsingle, Finset.prod_singleton] at hprod
      exact ⟨(p + 1).factorization 2, hprod.symm⟩
    have hzero : 0 ∉ S := by
      intro h
      exact (by decide : ¬ Nat.Prime 0) (hprime 0 h).1
    have hpred : ∀ p ∈ S \ T, ∃ q ∈ S, q ∣ p + 1 := by
      intro p hp
      obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hp
      by_contra hno
      exact hpT ((hTmem p).mpr ⟨hpS, hno⟩)
    have hAbound : A ≤ ∏ p ∈ T, W p :=
      L4 S T (fun q p => q ∣ p + 1) W hTS hzero hW0
        (fun q hq => (hW q hq).1) (fun q hq => (hW q hq).2.1) hWrel
        (fun q hq p hp r hr hqp hqr =>
          (hdiv q (hprime q hq).1 (hprime q hq).2).2.2.2.1 p hp r hr hqp hqr)
        hpred
    have hstrict := L9 S T W hTS hTpow
      (fun p hp => ⟨(hW p (hTS hp)).1, (hW p (hTS hp)).2.2⟩)
      hW3 hW31 hW127 hW7 h31 h127
    have hpow : (16384 : ℚ) ≤ (2 : ℚ) ^ m := by
      calc
        (16384 : ℚ) = (2 : ℚ) ^ 14 := by norm_num
        _ ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm14
    have hA0 : 0 ≤ A := by
      dsimp only [A]
      apply Finset.prod_nonneg
      intro p hp
      positivity
    rw [pow_succ] at hA
    have hAX : (2 : ℚ) ^ m * (2 - A) = A := by
      linear_combination -hA
    have hA2 : A ≤ 2 := by
      by_contra! hgt
      have hneg : (2 : ℚ) ^ m * (2 - A) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hgt)
      rw [hAX] at hneg
      exact (not_lt_of_ge hA0) hneg
    have hmul : (16384 : ℚ) * (2 - A) ≤ A := by
      calc
        (16384 : ℚ) * (2 - A) ≤ (2 : ℚ) ^ m * (2 - A) :=
          mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hA2)
        _ = A := hAX
    have hlower : (2 : ℚ) ≤ ((16385 : ℚ) / 16384) * A := by
      linarith only [hmul]
    have hupper := mul_le_mul_of_nonneg_left hAbound
      (show (0 : ℚ) ≤ 16385 / 16384 by norm_num)
    exact (not_lt_of_ge (hlower.trans hupper)) hstrict

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1_H2_R1.H3 := by
  intro n hn hsq hm h3
  exact L10 n hn hsq hm h3
