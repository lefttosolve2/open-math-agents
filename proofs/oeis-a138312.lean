import OMAStatements.S_oeis_a138312

namespace OeisA138312Proof

open Filter Topology

private noncomputable def w (d : ℕ) : ℝ :=
  if d = 0 then 0
  else ∏ p ∈ d.primeFactors,
    if d.factorization p = 1 then 1 / ((p : ℝ) * ((p : ℝ) - 1))
    else if d.factorization p = 2 then -(1 / ((p : ℝ) * ((p : ℝ) - 1)))
    else 0

private lemma w_zero : w 0 = 0 := by simp [w]

private lemma w_one : w 1 = 1 := by simp [w]

private lemma w_prime {p : ℕ} (hp : p.Prime) :
    w p = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  simp [w, hp.ne_zero, hp.primeFactors, hp.factorization_self]

private lemma w_prime_sq {p : ℕ} (hp : p.Prime) :
    w (p ^ 2) = -(1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have hpf : (p ^ 2).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by norm_num : 2 ≠ 0), hp.primeFactors]
  have hfac : (p ^ 2).factorization p = 2 := by
    simp [hp.factorization_pow]
  simp only [w, hne, ↓reduceIte, hpf, Finset.prod_singleton, hfac]
  norm_num

private lemma w_prime_pow_of_ge_three {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    w (p ^ e) = 0 := by
  have he0 : e ≠ 0 := by omega
  have hne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have hpf : (p ^ e).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p he0, hp.primeFactors]
  have hfac : (p ^ e).factorization p = e := by
    simp [hp.factorization_pow]
  have h1 : e ≠ 1 := by omega
  have h2 : e ≠ 2 := by omega
  simp only [w, hne, ↓reduceIte, hpf, Finset.prod_singleton, hfac, h1, h2]

private lemma w_eq_zero_of_three_le_factorization {d p : ℕ} (h : 3 ≤ d.factorization p) :
    w d = 0 := by
  by_cases hd : d = 0
  · simp [hd, w]
  · simp only [w, hd, ↓reduceIte]
    have hp_mem : p ∈ d.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    refine Finset.prod_eq_zero hp_mem ?_
    have h1 : d.factorization p ≠ 1 := by omega
    have h2 : d.factorization p ≠ 2 := by omega
    simp [h1, h2]

private lemma w_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) : w (a * b) = w a * w b := by
  by_cases ha : a = 0
  · simp [ha, w]
  by_cases hb : b = 0
  · simp [hb, w]
  have hmul : a * b ≠ 0 := mul_ne_zero ha hb
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    have hdvd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hab.gcd_eq_one] at hdvd
    exact hp.not_dvd_one hdvd
  simp only [w, ha, hb, hmul, ↓reduceIte]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hpa => ?_
    have hpb : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hpa
    have hfb : b.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpb
      exact hpb
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hfb, add_zero]
  · refine Finset.prod_congr rfl fun p hpb => ?_
    have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hpb
    have hfa : a.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpa
      exact hpa
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hfa, zero_add]

private noncomputable def gAF : ArithmeticFunction ℝ where
  toFun d := (d : ℝ) * w d
  map_zero' := by simp [w]

private noncomputable def hAF : ArithmeticFunction ℝ where
  toFun k := (k : ℝ) * ((ArithmeticFunction.moebius k : ℝ)) ^ 2 / (Nat.totient k : ℝ)
  map_zero' := by simp

private lemma gAF_isMultiplicative : gAF.IsMultiplicative := by
  refine ⟨by simp [gAF, w_one], fun {a b} hab => ?_⟩
  simp only [gAF, ArithmeticFunction.coe_mk, Nat.cast_mul, w_mul_of_coprime hab]
  ring

private lemma hAF_isMultiplicative : hAF.IsMultiplicative := by
  refine ⟨by simp [hAF], fun {a b} hab => ?_⟩
  simp only [hAF, ArithmeticFunction.coe_mk]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, Nat.totient_mul hab]
  push_cast
  ring

private lemma zeta_real_isMultiplicative :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative := by
  refine ⟨by simp, fun {a b} _ => ?_⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

private lemma gAF_mul_zeta_eq_hAF :
    gAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = hAF := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (gAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
    (gAF_isMultiplicative.mul zeta_real_isMultiplicative) hAF hAF_isMultiplicative]
  intro p i hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rcases i with _ | _ | i
  · simp [gAF_isMultiplicative.map_one, hAF_isMultiplicative.map_one]
  · rw [pow_one, ArithmeticFunction.coe_mul_zeta_apply]
    have hdiv : p.divisors = {1, p} := hp.divisors
    rw [hdiv, Finset.sum_pair hp.ne_one.symm]
    simp only [gAF, hAF, ArithmeticFunction.coe_mk, Nat.cast_one, w_one, w_prime hp,
      ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
    rw [Nat.cast_sub hp.one_le]
    push_cast
    field_simp
    ring
  · rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, gAF, hAF, ArithmeticFunction.coe_mk]
    have hsub : Finset.range 3 ⊆ Finset.range (i + 2 + 1) :=
      Finset.range_mono (by omega)
    have hsum :
        ∑ j ∈ Finset.range (i + 2 + 1), ((p ^ j : ℕ) : ℝ) * w (p ^ j) =
        ∑ j ∈ Finset.range 3, ((p ^ j : ℕ) : ℝ) * w (p ^ j) := by
      symm
      refine Finset.sum_subset hsub fun j _ hj => ?_
      have hj3 : 3 ≤ j := by
        simp only [Finset.mem_range, not_lt] at hj
        exact hj
      simp [w_prime_pow_of_ge_three hp hj3]
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, Nat.cast_one, w_one, w_prime hp, w_prime_sq hp, Nat.cast_pow]
    have hnsq : ¬ Squarefree (p ^ (i + 2)) := by
      intro hsq
      have hdvd : p * p ∣ p ^ (i + 2) := by
        rw [← sq]
        exact pow_dvd_pow p (by omega)
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    push_cast
    field_simp
    ring

private lemma moebius_sq_div_totient_eq_sum {k : ℕ} (hk : k ≠ 0) :
    ((ArithmeticFunction.moebius k : ℝ)) ^ 2 / (Nat.totient k : ℝ) =
      ∑ d ∈ k.divisors, w d * (1 / ((k / d : ℕ) : ℝ)) := by
  have h := congr_arg (fun f : ArithmeticFunction ℝ => f k) gAF_mul_zeta_eq_hAF
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simp only [gAF, hAF, ArithmeticFunction.coe_mk] at h
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h2 :
      ((ArithmeticFunction.moebius k : ℝ)) ^ 2 / (Nat.totient k : ℝ) =
      (∑ d ∈ k.divisors, (d : ℝ) * w d) / (k : ℝ) := by
    rw [h]
    field_simp
  rw [h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hk hdvd
  have hq0 : k / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd⟩
  have hmul : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hqR : ((k / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rw [hmul]
  field_simp

private lemma harmonic_cast_eq_sum_Icc (m : ℕ) :
    (harmonic m : ℝ) = ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_div]

private lemma F_eq_sum_w_harmonic (n : ℕ) :
    OMA.S_oeis_a138312.F n = ∑ d ∈ Finset.Icc 1 n, w d * (harmonic (n / d) : ℝ) := by
  unfold OMA.S_oeis_a138312.F
  have hL :
      ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℝ)) ^ 2 / (Nat.totient k : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, w d * (1 / ((k / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by
      simp only [Finset.mem_Icc] at hk
      omega
    exact moebius_sq_div_totient_eq_sum hk0
  have hR :
      ∑ d ∈ Finset.Icc 1 n, w d * (harmonic (n / d) : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d), w d * (1 / (m : ℝ)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [harmonic_cast_eq_sum_Icc, Finset.mul_sum]
  rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨x.2, x.1 / x.2⟩)
    (fun y => ⟨y.1 * y.2, y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hk1, hkn⟩, hdvd, hk0⟩
    have hd0 : x.2 ≠ 0 := ne_zero_of_dvd_ne_zero hk0 hdvd
    have hdle : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hdvd
    refine ⟨⟨by omega, by omega⟩, ?_, Nat.div_le_div_right hkn⟩
    exact Nat.div_pos hdle (by omega)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy ⊢
    rcases hy with ⟨⟨hd1, hdn⟩, ⟨hm1, hmn⟩⟩
    have hmul_pos : 1 ≤ y.1 * y.2 := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have hmul_le : y.1 * y.2 ≤ n :=
      le_trans (Nat.mul_le_mul_left y.1 hmn) (Nat.mul_div_le n y.1)
    exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_right y.1 y.2, by omega⟩
  · intro x hx
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
    exact Sigma.ext (Nat.mul_div_cancel' hx.2.1) (heq_of_eq rfl)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 (by omega)))
  · intro x _
    rfl

private def S (P : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ p ∈ P, p ^ 2)).filter
    (fun d => ∀ p ∈ d.primeFactors, p ∈ P ∧ d.factorization p ≤ 2)

private lemma mem_S {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ} :
    d ∈ S P ↔ d ≠ 0 ∧ (∀ p ∈ d.primeFactors, p ∈ P) ∧ (∀ p, d.factorization p ≤ 2) := by
  simp only [S, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hcond⟩
    refine ⟨by omega, fun p hp => (hcond p hp).1, fun p => ?_⟩
    by_cases hp : p ∈ d.primeFactors
    · exact (hcond p hp).2
    · have h0 : d.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
        exact hp
      omega
  · rintro ⟨hd0, hpf, h2⟩
    refine ⟨⟨by omega, ?_⟩, fun p hp => ⟨hpf p hp, h2 p⟩⟩
    have hprod : d = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
      have h1 := (Nat.prod_factorization_pow_eq_self hd0).symm
      rw [Finsupp.prod, Nat.support_factorization] at h1
      exact h1
    rw [hprod]
    calc
      ∏ p ∈ d.primeFactors, p ^ (d.factorization p)
          ≤ ∏ p ∈ d.primeFactors, p ^ 2 := by
            refine Finset.prod_le_prod' fun p hp => ?_
            exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h2 p)
      _ ≤ ∏ p ∈ P, p ^ 2 := by
            refine Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => hpf p hp) ?_
            intro p hp _
            have := (hP p hp).one_le
            exact Nat.one_le_pow 2 p (by omega)

private lemma S_empty : S ∅ = {1} := by
  ext d
  rw [mem_S (by simp), Finset.mem_singleton]
  constructor
  · rintro ⟨hd0, hpf, _⟩
    have hempty : d.primeFactors = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p hp => Finset.notMem_empty p (hpf p hp)
    have h1 := (Nat.prod_factorization_pow_eq_self hd0).symm
    rw [Finsupp.prod, Nat.support_factorization, hempty, Finset.prod_empty] at h1
    exact h1
  · rintro rfl
    simp

private lemma coprime_of_mem_S {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p d : ℕ} (hp : p.Prime) (hpP : p ∉ P) (hd : d ∈ S P) : p.Coprime d := by
  rw [mem_S hP] at hd
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  exact hpP (hd.2.1 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hd.1⟩))

private lemma factorization_eq_zero_of_mem_S {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p d : ℕ} (hpP : p ∉ P) (hd : d ∈ S P) : d.factorization p = 0 := by
  rw [mem_S hP] at hd
  by_contra hne
  have hp_mem : p ∈ d.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hne
  exact hpP (hd.2.1 p hp_mem)

private lemma sum_S_insert {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) (f : ℕ → ℝ) :
    ∑ d ∈ S (insert p P), f d = ∑ d ∈ S P, (f d + f (p * d) + f (p ^ 2 * d)) := by
  have hP' : ∀ q ∈ insert p P, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqP
    · exact hp
    · exact hP q hqP
  let S0 : Finset ℕ := S P
  let S1 : Finset ℕ := (S P).image (p * ·)
  let S2 : Finset ℕ := (S P).image (p ^ 2 * ·)
  have hfac_pow_mul : ∀ k m, m ∈ S P → (p ^ k * m).factorization p = k := by
    intro k m hm
    have hm0 : m ≠ 0 := ((mem_S hP).mp hm).1
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      factorization_eq_zero_of_mem_S hP hpP hm, add_zero]
  have hpow_mem : ∀ k ≤ 2, ∀ m ∈ S P, p ^ k * m ∈ S (insert p P) := by
    intro k hk m hm
    have hmS := (mem_S hP).mp hm
    rw [mem_S hP']
    have hmul0 : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero k hp.ne_zero) hmS.1
    refine ⟨hmul0, ?_, ?_⟩
    · intro q hq
      rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hmS.1, Finset.mem_union] at hq
      rcases hq with hqp | hqm
      · rcases eq_or_ne k 0 with rfl | hk0
        · simp at hqp
        · rw [Nat.primeFactors_pow p hk0, hp.primeFactors, Finset.mem_singleton] at hqp
          exact Finset.mem_insert.mpr (Or.inl hqp)
      · exact Finset.mem_insert.mpr (Or.inr (hmS.2.1 q hqm))
    · intro q
      rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hmS.1, Finsupp.add_apply,
        hp.factorization_pow]
      by_cases hqp : q = p
      · subst hqp
        rw [Finsupp.single_eq_same, factorization_eq_zero_of_mem_S hP hpP hm, add_zero]
        exact hk
      · rw [Finsupp.single_eq_of_ne hqp, zero_add]
        exact hmS.2.2 q
  have hEq : S (insert p P) = S0 ∪ S1 ∪ S2 := by
    ext d
    simp only [Finset.mem_union, S0, S1, S2, Finset.mem_image]
    constructor
    · intro hd
      have hdS := (mem_S hP').mp hd
      set k := d.factorization p
      have hk : k ≤ 2 := hdS.2.2 p
      have hdvd : p ^ k ∣ d := Nat.ordProj_dvd d p
      set m := d / p ^ k
      have hdm : p ^ k * m = d := Nat.mul_div_cancel' hdvd
      have hm0 : m ≠ 0 := by
        intro hm0
        rw [hm0, mul_zero] at hdm
        exact hdS.1 hdm.symm
      have hm_fac : ∀ q, m.factorization q = if q = p then 0 else d.factorization q := by
        intro q
        have hmul := congr_arg (fun g : ℕ →₀ ℕ => g q)
          (Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0)
        rw [hdm, Finsupp.add_apply, hp.factorization_pow] at hmul
        by_cases hqp : q = p
        · subst hqp
          simp only [Finsupp.single_eq_same, ↓reduceIte] at hmul ⊢
          omega
        · simp only [Finsupp.single_eq_of_ne hqp, zero_add, hqp, ↓reduceIte] at hmul ⊢
          exact hmul.symm
      have hmS : m ∈ S P := by
        rw [mem_S hP]
        refine ⟨hm0, ?_, ?_⟩
        · intro q hq
          have hqne : m.factorization q ≠ 0 := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
            exact hq
          have hqp : q ≠ p := by
            intro hqp
            rw [hm_fac q, if_pos hqp] at hqne
            exact hqne rfl
          have hqd : q ∈ d.primeFactors := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff]
            rw [hm_fac q, if_neg hqp] at hqne
            exact hqne
          rcases Finset.mem_insert.mp (hdS.2.1 q hqd) with hqeq | hqP
          · exact absurd hqeq hqp
          · exact hqP
        · intro q
          rw [hm_fac q]
          split_ifs
          · omega
          · exact hdS.2.2 q
      interval_cases k
      · left; left
        simp only [pow_zero, one_mul] at hdm
        exact hdm ▸ hmS
      · left; right
        exact ⟨m, hmS, by simpa using hdm⟩
      · right
        exact ⟨m, hmS, hdm⟩
    · rintro ((h0 | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩)
      · simpa using hpow_mem 0 (by omega) d h0
      · simpa using hpow_mem 1 (by omega) m hm
      · exact hpow_mem 2 (by omega) m hm
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx1 with ⟨m, hm, rfl⟩
    have h0 := factorization_eq_zero_of_mem_S hP hpP hx0
    have h1 := hfac_pow_mul 1 m hm
    rw [pow_one] at h1
    omega
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro x hx01 hx2
    rcases Finset.mem_image.mp hx2 with ⟨m, hm, rfl⟩
    have h2 := hfac_pow_mul 2 m hm
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · have h0 := factorization_eq_zero_of_mem_S hP hpP hx0
      omega
    · rcases Finset.mem_image.mp hx1 with ⟨m', hm', heq⟩
      have h1 := hfac_pow_mul 1 m' hm'
      rw [pow_one, heq] at h1
      omega
  rw [hEq, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01]
  have hS1 : ∑ d ∈ S1, f d = ∑ d ∈ S P, f (p * d) :=
    Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hp.ne_zero h)
  have hS2 : ∑ d ∈ S2, f d = ∑ d ∈ S P, f (p ^ 2 * d) :=
    Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) h)
  rw [hS1, hS2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private lemma sum_S_w {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ S P, w d = 1 := by
  induction P using Finset.induction with
  | empty => simp [S_empty, w_one]
  | @insert p P hpP ih =>
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    rw [sum_S_insert hP' hp hpP]
    have hcongr : ∑ d ∈ S P, (w d + w (p * d) + w (p ^ 2 * d)) = ∑ d ∈ S P, w d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hcop : p.Coprime d := coprime_of_mem_S hP' hp hpP hd
      rw [w_mul_of_coprime hcop, w_mul_of_coprime (hcop.pow_left 2), w_prime hp, w_prime_sq hp]
      ring
    rw [hcongr, ih hP']

private lemma sum_S_w_log {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ S P, w d * Real.log d = - ∑ p ∈ P, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  induction P using Finset.induction with
  | empty => simp [S_empty, w_one]
  | @insert p P hpP ih =>
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [sum_S_insert hP' hp hpP]
    have hcongr :
        ∑ d ∈ S P,
          (w d * Real.log d + w (p * d) * Real.log (p * d : ℕ) +
            w (p ^ 2 * d) * Real.log (p ^ 2 * d : ℕ)) =
        ∑ d ∈ S P, (w d * Real.log d - (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) * w d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := ((mem_S hP').mp hd).1
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have hcop : p.Coprime d := coprime_of_mem_S hP' hp hpP hd
      rw [w_mul_of_coprime hcop, w_mul_of_coprime (hcop.pow_left 2), w_prime hp, w_prime_sq hp]
      rw [Nat.cast_mul, Real.log_mul hpR hdR, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_ne_zero 2 hpR) hdR, Real.log_pow]
      push_cast
      ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_S_w hP', mul_one, ih hP',
      Finset.sum_insert hpP]
    ring

private lemma sum_S_abs_w_rpow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ S P, |w d| * (d : ℝ) ^ (1 / 4 : ℝ) =
      ∏ p ∈ P, (1 + |w p| * (p : ℝ) ^ (1 / 4 : ℝ) +
        |w (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
  induction P using Finset.induction with
  | empty => simp [S_empty, w_one]
  | @insert p P hpP ih =>
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    rw [sum_S_insert hP' hp hpP, Finset.prod_insert hpP]
    have hcongr :
        ∑ d ∈ S P,
          (|w d| * (d : ℝ) ^ (1 / 4 : ℝ) +
            |w (p * d)| * ((p * d : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
            |w (p ^ 2 * d)| * ((p ^ 2 * d : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
        ∑ d ∈ S P,
          (1 + |w p| * (p : ℝ) ^ (1 / 4 : ℝ) +
            |w (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) *
          (|w d| * (d : ℝ) ^ (1 / 4 : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hcop : p.Coprime d := coprime_of_mem_S hP' hp hpP hd
      rw [w_mul_of_coprime hcop, w_mul_of_coprime (hcop.pow_left 2), abs_mul, abs_mul]
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg d)]
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg (p ^ 2)) (Nat.cast_nonneg d)]
      ring
    rw [hcongr, ← Finset.mul_sum, ih hP']

private lemma log_le_div_mul_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx α] at h1
  have h2 : α * Real.log x ≤ x ^ α := by linarith
  have h3 : (1 / α) * (α * Real.log x) ≤ (1 / α) * x ^ α :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hα0 : α ≠ 0 := ne_of_gt hα
  calc
    Real.log x = (1 / α) * (α * Real.log x) := by field_simp
    _ ≤ (1 / α) * x ^ α := h3

private lemma inv_prime_mul_pred_le {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ (mul_pos hp_pos hp1_pos) (sq_pos_of_pos hp_pos)]
  nlinarith

private lemma prime_euler_term_le {p : ℕ} (hp : p.Prime) :
    |w p| * (p : ℝ) ^ (1 / 4 : ℝ) + |w (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
      4 / (p : ℝ) ^ (3 / 2 : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := le_of_lt hp_pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hwp : |w p| = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [w_prime hp, abs_of_pos (by positivity)]
  have hwp2 : |w (p ^ 2)| = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [w_prime_sq hp, abs_neg, abs_of_pos (by positivity)]
  have hr1 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hr2 : ((p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_nn]
    norm_num
  have hpow : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ 2 := by
    rw [← Real.rpow_add hp_pos]
    norm_num
  have hdiv : (2 / (p : ℝ) ^ 2) * (p : ℝ) ^ (1 / 2 : ℝ) = 2 / (p : ℝ) ^ (3 / 2 : ℝ) := by
    have h32_pos : (0 : ℝ) < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt (sq_pos_of_pos hp_pos)) (ne_of_gt h32_pos)]
    linear_combination 2 * hpow
  rw [hwp, hwp2, hr2]
  have hinv := inv_prime_mul_pred_le hp
  have hpos_r1 : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hp_nn _
  have hpos_r2 : 0 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hp_nn _
  have hA : 1 / ((p : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ^ (1 / 4 : ℝ) ≤
      (2 / (p : ℝ) ^ 2) * (p : ℝ) ^ (1 / 2 : ℝ) :=
    mul_le_mul hinv hr1 hpos_r1 (by positivity)
  have hB : 1 / ((p : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ^ (1 / 2 : ℝ) ≤
      (2 / (p : ℝ) ^ 2) * (p : ℝ) ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hinv hpos_r2
  calc
    1 / ((p : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ^ (1 / 4 : ℝ) +
        1 / ((p : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ^ (1 / 2 : ℝ)
        ≤ (2 / (p : ℝ) ^ 2) * (p : ℝ) ^ (1 / 2 : ℝ) +
          (2 / (p : ℝ) ^ 2) * (p : ℝ) ^ (1 / 2 : ℝ) := add_le_add hA hB
    _ = 2 / (p : ℝ) ^ (3 / 2 : ℝ) + 2 / (p : ℝ) ^ (3 / 2 : ℝ) := by rw [hdiv]
    _ = 4 / (p : ℝ) ^ (3 / 2 : ℝ) := by ring

private lemma summable_four_div_rpow :
    Summable (fun n : ℕ => 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h4 := h.mul_left 4
  have hfun : (fun n : ℕ => 4 * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) =
      (fun n : ℕ => 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    ext n; ring
  rwa [hfun] at h4

private lemma sum_S_abs_w_rpow_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ S P, |w d| * (d : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [sum_S_abs_w_rpow hP]
  calc
    ∏ p ∈ P, (1 + |w p| * (p : ℝ) ^ (1 / 4 : ℝ) +
        |w (p ^ 2)| * ((p ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))
        ≤ ∏ p ∈ P, Real.exp (4 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro p _
            positivity
          · intro p hp
            have h1 := prime_euler_term_le (hP p hp)
            have h2 := Real.add_one_le_exp (4 / (p : ℝ) ^ (3 / 2 : ℝ))
            linarith
    _ = Real.exp (∑ p ∈ P, 4 / (p : ℝ) ^ (3 / 2 : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          exact summable_four_div_rpow.sum_le_tsum P (fun n _ => by positivity)

private lemma summable_abs_w_rpow :
    Summable (fun d : ℕ => |w d| * (d : ℝ) ^ (1 / 4 : ℝ)) := by
  refine summable_of_sum_le (c := Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ))) ?_ ?_
  · intro d
    positivity
  · intro u
    let P : Finset ℕ := u.biUnion Nat.primeFactors
    have hP : ∀ p ∈ P, p.Prime := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨d, _, hpd⟩
      exact Nat.prime_of_mem_primeFactors hpd
    have hsub :
        ∑ d ∈ u, |w d| * (d : ℝ) ^ (1 / 4 : ℝ) =
        ∑ d ∈ u ∩ S P, |w d| * (d : ℝ) ^ (1 / 4 : ℝ) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun d hdu hdn => ?_
      have hd_notS : d ∉ S P := fun hdS => hdn (Finset.mem_inter.mpr ⟨hdu, hdS⟩)
      by_cases hd0 : d = 0
      · simp [hd0, w_zero]
      · have hpf : ∀ p ∈ d.primeFactors, p ∈ P := fun p hp =>
          Finset.mem_biUnion.mpr ⟨d, hdu, hp⟩
        have hnot2 : ¬ ∀ p, d.factorization p ≤ 2 := fun h2 =>
          hd_notS ((mem_S hP).mpr ⟨hd0, hpf, h2⟩)
        push Not at hnot2
        rcases hnot2 with ⟨p, hp3⟩
        simp [w_eq_zero_of_three_le_factorization hp3]
    rw [hsub]
    calc
      ∑ d ∈ u ∩ S P, |w d| * (d : ℝ) ^ (1 / 4 : ℝ)
          ≤ ∑ d ∈ S P, |w d| * (d : ℝ) ^ (1 / 4 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun d _ _ => by positivity)
      _ ≤ Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := sum_S_abs_w_rpow_le hP

private lemma summable_abs_w : Summable (fun d : ℕ => |w d|) := by
  refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) ?_ summable_abs_w_rpow
  intro d
  by_cases hd : d = 0
  · simp [hd, w_zero]
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have hr : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
    calc
      |w d| = |w d| * 1 := (mul_one _).symm
      _ ≤ |w d| * (d : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)

private lemma summable_w : Summable w :=
  Summable.of_norm (by simpa [Real.norm_eq_abs] using summable_abs_w)

private lemma summable_abs_w_log : Summable (fun d : ℕ => |w d| * Real.log d) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_abs_w_rpow.mul_left 4)
  · intro d
    by_cases hd : d = 0
    · simp [hd, w_zero]
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      exact mul_nonneg (abs_nonneg _) (Real.log_nonneg hd1)
  · intro d
    by_cases hd : d = 0
    · simp [hd, w_zero]
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hlog : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
        simpa using log_le_div_mul_rpow hd_pos (by norm_num : (0 : ℝ) < 1 / 4)
      calc
        |w d| * Real.log (d : ℝ) ≤ |w d| * (4 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
        _ = 4 * (|w d| * (d : ℝ) ^ (1 / 4 : ℝ)) := by ring

private lemma summable_w_log : Summable (fun d : ℕ => w d * Real.log d) := by
  refine Summable.of_norm ?_
  have h : (fun d : ℕ => ‖w d * Real.log d‖) = (fun d : ℕ => |w d| * Real.log d) := by
    ext d
    by_cases hd : d = 0
    · simp [hd, w_zero]
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hd1)]
  rw [h]
  exact summable_abs_w_log

private lemma summable_bound : Summable (fun d : ℕ => |w d| * (Real.log d + 1)) := by
  have h : (fun d : ℕ => |w d| * (Real.log d + 1)) =
      (fun d : ℕ => |w d| * Real.log d + |w d|) := by
    ext d; ring
  rw [h]
  exact summable_abs_w_log.add summable_abs_w

private lemma summable_primes_term :
    Summable (fun p : Nat.Primes => Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hsub : Summable (fun p : Nat.Primes => 4 / ((p : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
    summable_four_div_rpow.subtype {n : ℕ | n.Prime}
  refine Summable.of_nonneg_of_le ?_ ?_ hsub
  · intro p
    have hp : p.1.Prime := p.2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact div_nonneg (Real.log_nonneg hp1) (by nlinarith)
  · intro p
    have hp : p.1.Prime := p.2
    set x : ℝ := ((p : ℕ) : ℝ)
    have hx2 : (2 : ℝ) ≤ x := by
      show (2 : ℝ) ≤ ((p : ℕ) : ℝ)
      exact_mod_cast hp.two_le
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlog : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      simpa using log_le_div_mul_rpow hx_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hinv : 1 / (x * (x - 1)) ≤ 2 / x ^ 2 := inv_prime_mul_pred_le hp
    have hpow : x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ 2 := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    have h32_pos : (0 : ℝ) < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    calc
      Real.log x / (x * (x - 1))
          = (1 / (x * (x - 1))) * Real.log x := by ring
      _ ≤ (2 / x ^ 2) * (2 * x ^ (1 / 2 : ℝ)) :=
            mul_le_mul hinv hlog (Real.log_nonneg (by linarith)) (by positivity)
      _ = (4 * x ^ (1 / 2 : ℝ)) / x ^ 2 := by ring
      _ = 4 / x ^ (3 / 2 : ℝ) := by
            rw [div_eq_div_iff (ne_of_gt (sq_pos_of_pos hx_pos)) (ne_of_gt h32_pos)]
            linear_combination 4 * hpow

private lemma tendsto_sum_S_of_summable {f : ℕ → ℝ} (hf : Summable f)
    (h0 : ∀ d, w d = 0 → f d = 0) :
    Tendsto (fun N => ∑ d ∈ S ((Finset.range N).filter Nat.Prime), f d)
      atTop (𝓝 (∑' d, f d)) := by
  let T : ℕ → Finset ℕ := fun N => S ((Finset.range N).filter Nat.Prime) ∪ Finset.range N
  have hEq : ∀ N,
      ∑ d ∈ S ((Finset.range N).filter Nat.Prime), f d = ∑ d ∈ T N, f d := by
    intro N
    refine Finset.sum_subset Finset.subset_union_left fun d hdT hdS => ?_
    have hdR : d ∈ Finset.range N := by
      rcases Finset.mem_union.mp hdT with h | h
      · exact absurd h hdS
      · exact h
    have hd_lt : d < N := Finset.mem_range.mp hdR
    by_cases hd0 : d = 0
    · exact h0 d (hd0 ▸ w_zero)
    · have hP : ∀ p ∈ (Finset.range N).filter Nat.Prime, p.Prime := fun p hp =>
        (Finset.mem_filter.mp hp).2
      have hpf : ∀ p ∈ d.primeFactors, p ∈ (Finset.range N).filter Nat.Prime := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_of_mem_primeFactors hp⟩
        have hle : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_primeFactors hp)
        omega
      have hnot2 : ¬ ∀ p, d.factorization p ≤ 2 := fun h2 =>
        hdS ((mem_S hP).mpr ⟨hd0, hpf, h2⟩)
      push Not at hnot2
      rcases hnot2 with ⟨p, hp3⟩
      exact h0 d (w_eq_zero_of_three_le_factorization hp3)
  simp_rw [hEq]
  have hT : Tendsto T atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup id + 1, fun n hn => ?_⟩
    intro x hx
    refine Finset.mem_union_right _ (Finset.mem_range.mpr ?_)
    have hxle : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  exact hf.hasSum.comp hT

private lemma tendsto_sum_primes :
    Tendsto
      (fun N => ∑ p ∈ (Finset.range N).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
      atTop
      (𝓝 (∑' p : Nat.Primes, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) := by
  let U : ℕ → Finset Nat.Primes := fun N => (Finset.range N).subtype Nat.Prime
  have hEq : ∀ N,
      ∑ p ∈ (Finset.range N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
      ∑ p ∈ U N, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro N
    symm
    refine Finset.sum_bij (fun (p : Nat.Primes) _ => (p : ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      have hpR : (p : ℕ) ∈ Finset.range N := Finset.mem_subtype.mp hp
      exact Finset.mem_filter.mpr ⟨hpR, p.2⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnR, hnP⟩
      exact ⟨⟨n, hnP⟩, Finset.mem_subtype.mpr hnR, rfl⟩
    · intro p _
      rfl
  simp_rw [hEq]
  have hU : Tendsto U atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨(s.image Subtype.val).sup id + 1, fun n hn => ?_⟩
    intro p hp
    have hple : (p : ℕ) ≤ (s.image Subtype.val).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hp)
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega))
  exact summable_primes_term.hasSum.comp hU

private lemma tsum_w : ∑' d : ℕ, w d = 1 := by
  have h1 := tendsto_sum_S_of_summable summable_w (fun _ h => h)
  have h2 : (fun N => ∑ d ∈ S ((Finset.range N).filter Nat.Prime), w d) = fun _ => (1 : ℝ) := by
    ext N
    exact sum_S_w (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma tsum_w_neg_log :
    ∑' d : ℕ, w d * (- Real.log d) =
      ∑' p : Nat.Primes, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have h1 := tendsto_sum_S_of_summable summable_w_log (fun d hd => by simp [hd])
  have h2 :
      (fun N => ∑ d ∈ S ((Finset.range N).filter Nat.Prime), w d * Real.log d) =
      (fun N => - ∑ p ∈ (Finset.range N).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    ext N
    exact sum_S_w_log (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [h2] at h1
  have hEq : ∑' d : ℕ, w d * Real.log d =
      - ∑' p : Nat.Primes, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
    tendsto_nhds_unique h1 tendsto_sum_primes.neg
  have hneg : (fun d : ℕ => w d * (- Real.log d)) = fun d => -(w d * Real.log d) := by
    ext d; ring
  rw [hneg, tsum_neg, hEq, neg_neg]

private lemma harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  rw [harmonic_cast_eq_sum_Icc]
  exact Finset.sum_nonneg fun j _ => by positivity

private lemma harmonic_mono {a b : ℕ} (hab : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih =>
    rw [harmonic_succ]
    push_cast
    have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    linarith

private lemma log_div_le_harmonic_sub {a b : ℕ} (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) ≤ (harmonic b : ℝ) - (harmonic a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    rw [div_self ha, Real.log_one, sub_self]
  | succ k _ ih =>
    rw [harmonic_succ]
    push_cast
    have hstep : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1)⁻¹ := by
      have hpos : (0 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have hlog :
        Real.log (((k : ℝ) + 1 + 1) / ((a : ℝ) + 1)) =
        Real.log (((k : ℝ) + 1) / ((a : ℝ) + 1)) +
          Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    linarith

private lemma harmonic_sub_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (harmonic b : ℝ) - (harmonic a : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self haR, Real.log_one, sub_self]
  | succ k hak ih =>
    rw [harmonic_succ]
    push_cast
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : ((k : ℝ) + 1)⁻¹ ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) by positivity)
      have h2 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) = - Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have h3 : (k : ℝ) / ((k : ℝ) + 1) - 1 = - ((k : ℝ) + 1)⁻¹ := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have hlog :
        Real.log (((k : ℝ) + 1) / (a : ℝ)) =
        Real.log ((k : ℝ) / (a : ℝ)) + Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      field_simp
    linarith

private lemma harmonic_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ Real.log (n : ℝ) + 1 := by
  have h := harmonic_sub_le_log_div (le_refl 1) hn
  have h1 : (harmonic 1 : ℝ) = 1 := by
    rw [harmonic_cast_eq_sum_Icc]
    simp
  rw [h1, Nat.cast_one, div_one] at h
  linarith

private lemma harmonic_sub_div_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (harmonic n : ℝ) - (harmonic (n / d) : ℝ) ≤ Real.log (d : ℝ) + 1 := by
  have hq1 : 1 ≤ n / d := Nat.div_pos hdn hd
  have hq_le : n / d ≤ n := Nat.div_le_self n d
  have h1 := harmonic_sub_le_log_div hq1 hq_le
  have hq_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat : n ≤ 2 * d * (n / d) := by
    have hdm := Nat.div_add_mod n d
    have hmod : n % d < d := Nat.mod_lt n (by omega)
    have hstep : d * (n / d) + d ≤ d * (n / d) + d * (n / d) :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right d (by omega)) _
    have h2 : d * (n / d) + d * (n / d) = 2 * d * (n / d) := by ring
    omega
  have hdiv_le : (n : ℝ) / ((n / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
    rw [div_le_iff₀ hq_pos]
    have hnatR : (n : ℝ) ≤ 2 * (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    (harmonic n : ℝ) - (harmonic (n / d) : ℝ)
        ≤ Real.log ((n : ℝ) / ((n / d : ℕ) : ℝ)) := h1
    _ ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by positivity) hdiv_le
    _ = Real.log 2 + Real.log (d : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hd_pos)
    _ ≤ Real.log (d : ℝ) + 1 := by linarith

private lemma tendsto_nat_div_div_self {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hrem : Tendsto (fun n : ℕ => ((n % d : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n => by positivity
    · refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmod : ((n % d : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast le_of_lt (Nat.mod_lt n (by omega))
      rw [div_le_div_iff₀ (mul_pos hd_pos hn_pos) hn_pos]
      nlinarith
  have hsub :
      Tendsto (fun n : ℕ => 1 / (d : ℝ) - ((n % d : ℕ) : ℝ) / ((d : ℝ) * (n : ℝ)))
        atTop (𝓝 (1 / (d : ℝ))) := by
    simpa using tendsto_const_nhds.sub hrem
  refine hsub.congr' ?_
  refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n d
  field_simp
  linarith

private lemma tendsto_harmonic_div_sub {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (harmonic (n / d) : ℝ) - (harmonic n : ℝ))
      atTop (𝓝 (- Real.log (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hq := tendsto_nat_div_div_self hd
  have hupper_ratio :
      Tendsto (fun n : ℕ => (n : ℝ) / ((n / d : ℕ) : ℝ)) atTop (𝓝 (d : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ => (((n / d : ℕ) : ℝ) / (n : ℝ))⁻¹)
        atTop (𝓝 (1 / (d : ℝ))⁻¹) :=
      hq.inv₀ (by positivity)
    simpa [inv_div, one_div] using hinv
  have hlower_ratio :
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (((n / d : ℕ) : ℝ) + 1)) atTop (𝓝 (d : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ))
        atTop (𝓝 (1 / (d : ℝ) + 0)) :=
      hq.add tendsto_one_div_atTop_nhds_zero_nat
    have hquot := h1.div h2 (by positivity)
    have hlim : ((1 : ℝ) + 0) / (1 / (d : ℝ) + 0) = (d : ℝ) := by field_simp; ring
    rw [hlim] at hquot
    refine hquot.congr' ?_
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : ((n / d : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp
  have hcont : ContinuousAt Real.log (d : ℝ) := Real.continuousAt_log hd0
  have hlow :
      Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 1) / (((n / d : ℕ) : ℝ) + 1)))
        atTop (𝓝 (Real.log (d : ℝ))) :=
    hcont.tendsto.comp hlower_ratio
  have hupp :
      Tendsto (fun n : ℕ => Real.log ((n : ℝ) / ((n / d : ℕ) : ℝ)))
        atTop (𝓝 (Real.log (d : ℝ))) :=
    hcont.tendsto.comp hupper_ratio
  have hdiff :
      Tendsto (fun n : ℕ => (harmonic n : ℝ) - (harmonic (n / d) : ℝ))
        atTop (𝓝 (Real.log (d : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · exact eventually_atTop.mpr ⟨d, fun n _ => log_div_le_harmonic_sub (Nat.div_le_self n d)⟩
    · exact eventually_atTop.mpr ⟨d, fun n hn =>
        harmonic_sub_le_log_div (Nat.div_pos hn hd) (Nat.div_le_self n d)⟩
  simpa [neg_sub] using hdiff.neg

private lemma tendsto_main_sum :
    Tendsto
      (fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, w d * ((harmonic (n / d) : ℝ) - (harmonic n : ℝ)))
      atTop (𝓝 (∑' d : ℕ, w d * (- Real.log d))) := by
  let g : ℕ → ℕ → ℝ := fun n d =>
    if d ∈ Finset.Icc 1 n then w d * ((harmonic (n / d) : ℝ) - (harmonic n : ℝ)) else 0
  have htsum : ∀ n,
      ∑' d : ℕ, g n d =
      ∑ d ∈ Finset.Icc 1 n, w d * ((harmonic (n / d) : ℝ) - (harmonic n : ℝ)) := by
    intro n
    rw [tsum_eq_sum (s := Finset.Icc 1 n) (fun d hd => by simp only [g, hd, ↓reduceIte])]
    refine Finset.sum_congr rfl fun d hd => by simp only [g, hd, ↓reduceIte]
  simp_rw [← htsum]
  refine tendsto_tsum_of_dominated_convergence summable_bound ?_ ?_
  · intro d
    by_cases hd : d = 0
    · subst hd
      have h0 : (fun n : ℕ => g n 0) = fun _ => w 0 * (- Real.log (0 : ℕ)) := by
        ext n
        simp [g, w_zero]
      rw [h0]
      exact tendsto_const_nhds
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      have hlim := (tendsto_harmonic_div_sub hd1).const_mul (w d)
      refine hlim.congr' ?_
      refine eventually_atTop.mpr ⟨d, fun n hn => ?_⟩
      have hmem : d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hd1, hn⟩
      simp only [g, hmem, ↓reduceIte]
  · refine Eventually.of_forall fun n d => ?_
    by_cases hmem : d ∈ Finset.Icc 1 n
    · simp only [g, hmem, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      rcases Finset.mem_Icc.mp hmem with ⟨hd1, hdn⟩
      have hmono : (harmonic (n / d) : ℝ) ≤ (harmonic n : ℝ) :=
        harmonic_mono (Nat.div_le_self n d)
      have habs : |(harmonic (n / d) : ℝ) - (harmonic n : ℝ)| =
          (harmonic n : ℝ) - (harmonic (n / d) : ℝ) := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [habs]
      exact mul_le_mul_of_nonneg_left (harmonic_sub_div_le hd1 hdn) (abs_nonneg _)
    · simp only [g, hmem, ↓reduceIte, norm_zero]
      by_cases hd : d = 0
      · simp [hd, w_zero]
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
        have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
        exact mul_nonneg (abs_nonneg _) (by linarith)

private lemma tendsto_tail_term :
    Tendsto (fun n : ℕ => (∑' k : ℕ, w (k + (n + 1))) * (harmonic n : ℝ))
      atTop (𝓝 0) := by
  let C : ℝ := ∑' d : ℕ, |w d| * (d : ℝ) ^ (1 / 4 : ℝ)
  have hC : 0 ≤ C := tsum_nonneg fun d => by positivity
  have hlim : Tendsto (fun n : ℕ => (9 * C) / (n : ℝ) ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hrpow
  refine squeeze_zero_norm' ?_ hlim
  refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr4_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hr8_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hs_abs_shift : Summable (fun k : ℕ => |w (k + (n + 1))|) :=
    summable_abs_w.comp_injective (add_left_injective (n + 1))
  have hs_rpow_shift :
      Summable (fun k : ℕ => |w (k + (n + 1))| * ((k + (n + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
    summable_abs_w_rpow.comp_injective (add_left_injective (n + 1))
  have htail_le : |∑' k : ℕ, w (k + (n + 1))| ≤ C / (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      |∑' k : ℕ, w (k + (n + 1))|
          ≤ ∑' k : ℕ, |w (k + (n + 1))| := by
            simpa [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun k => w (k + (n + 1)))
                (by simpa [Real.norm_eq_abs] using hs_abs_shift)
      _ ≤ ∑' k : ℕ,
            (|w (k + (n + 1))| * ((k + (n + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
              (n : ℝ) ^ (1 / 4 : ℝ) := by
            refine Summable.tsum_le_tsum ?_ hs_abs_shift (hs_rpow_shift.div_const _)
            intro k
            rw [le_div_iff₀ hr4_pos]
            have hle : (n : ℝ) ≤ ((k + (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ k + (n + 1))
            have hrle : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((k + (n + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (le_of_lt hn_pos) hle (by norm_num)
            exact mul_le_mul_of_nonneg_left hrle (abs_nonneg _)
      _ = (∑' k : ℕ, |w (k + (n + 1))| * ((k + (n + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
            (n : ℝ) ^ (1 / 4 : ℝ) := tsum_div_const
      _ ≤ C / (n : ℝ) ^ (1 / 4 : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hr4_pos)
            have hsplit := summable_abs_w_rpow.sum_add_tsum_nat_add (n + 1)
            have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), |w i| * (i : ℝ) ^ (1 / 4 : ℝ) :=
              Finset.sum_nonneg fun i _ => by positivity
            linarith
  have hH_le : (harmonic n : ℝ) ≤ 9 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := harmonic_le_log_add_one hn
    have h2 : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      simpa using log_le_div_mul_rpow hn_pos (by norm_num : (0 : ℝ) < 1 / 8)
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  have hrpow_mul : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (harmonic_nonneg n)]
  calc
    |∑' k : ℕ, w (k + (n + 1))| * (harmonic n : ℝ)
        ≤ (C / (n : ℝ) ^ (1 / 4 : ℝ)) * (9 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul htail_le hH_le (harmonic_nonneg n) (by positivity)
    _ = (9 * C) / (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt hr4_pos) (ne_of_gt hr8_pos)]
          linear_combination 9 * C * hrpow_mul

private lemma F_sub_harmonic_eq (n : ℕ) :
    OMA.S_oeis_a138312.F n - (harmonic n : ℝ) =
      (∑ d ∈ Finset.Icc 1 n, w d * ((harmonic (n / d) : ℝ) - (harmonic n : ℝ))) -
        (∑' k : ℕ, w (k + (n + 1))) * (harmonic n : ℝ) := by
  have hrange : ∑ d ∈ Finset.range (n + 1), w d = ∑ d ∈ Finset.Icc 1 n, w d := by
    have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : 0 ∉ Finset.Icc 1 n := by simp
    rw [hset, Finset.sum_insert h0, w_zero, zero_add]
  have hsplit := summable_w.sum_add_tsum_nat_add (n + 1)
  rw [hrange, tsum_w] at hsplit
  rw [F_eq_sum_w_harmonic n]
  have hH :
      (harmonic n : ℝ) =
      (∑ d ∈ Finset.Icc 1 n, w d * (harmonic n : ℝ)) +
        (∑' k : ℕ, w (k + (n + 1))) * (harmonic n : ℝ) := by
    calc
      (harmonic n : ℝ) = 1 * (harmonic n : ℝ) := (one_mul _).symm
      _ = ((∑ d ∈ Finset.Icc 1 n, w d) + ∑' k : ℕ, w (k + (n + 1))) * (harmonic n : ℝ) := by
            rw [hsplit]
      _ = (∑ d ∈ Finset.Icc 1 n, w d) * (harmonic n : ℝ) +
            (∑' k : ℕ, w (k + (n + 1))) * (harmonic n : ℝ) := add_mul _ _ _
      _ = (∑ d ∈ Finset.Icc 1 n, w d * (harmonic n : ℝ)) +
            (∑' k : ℕ, w (k + (n + 1))) * (harmonic n : ℝ) := by rw [Finset.sum_mul]
  have hsub :
      ∑ d ∈ Finset.Icc 1 n, w d * ((harmonic (n / d) : ℝ) - (harmonic n : ℝ)) =
      (∑ d ∈ Finset.Icc 1 n, w d * (harmonic (n / d) : ℝ)) -
        (∑ d ∈ Finset.Icc 1 n, w d * (harmonic n : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

end OeisA138312Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a138312.main := by
  have hlim :
      OMA.S_oeis_a138312.B3 - Real.eulerMascheroniConstant =
      ∑' d : ℕ, OeisA138312Proof.w d * (- Real.log d) := by
    unfold OMA.S_oeis_a138312.B3
    rw [add_sub_cancel_left, OeisA138312Proof.tsum_w_neg_log]
  rw [hlim]
  have hfun :
      (fun n : ℕ => OMA.S_oeis_a138312.F n - (harmonic n : ℝ)) =
      (fun n : ℕ =>
        (∑ d ∈ Finset.Icc 1 n,
          OeisA138312Proof.w d * ((harmonic (n / d) : ℝ) - (harmonic n : ℝ))) -
        (∑' k : ℕ, OeisA138312Proof.w (k + (n + 1))) * (harmonic n : ℝ)) := by
    ext n
    exact OeisA138312Proof.F_sub_harmonic_eq n
  rw [hfun]
  simpa using OeisA138312Proof.tendsto_main_sum.sub OeisA138312Proof.tendsto_tail_term
