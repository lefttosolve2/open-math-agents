import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2

/-!
# Odd-part anatomy and mod-3 parity split for occupied Mersenne-prime shifts

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H1` into three structurally
simpler shift-counting hypotheses by adjoining `3` to the finite odd-prime sieve `T`
and decomposing each surviving occupied prime `p ∈ S` according to `ordCompl[2] (1 + p)`:

1. Unconditionally, every Mersenne prime `q > 3` satisfies `7 ≤ q`, `q % 3 = 1`, and
   `q % 8 = 7`, so every `3`-sieved occupied prime `p ∈ S` satisfies `13 ≤ p`,
   `p % 3 = 1`, and `q ∣ ordCompl[2] (1 + p)`.
2. Pure two-power Mersenne shifts (`ordCompl[2] (1 + p) = q`) must have odd `2`-adic
   exponent `e = (1 + p).factorization 2` (otherwise `2^e * q ≡ 1 (mod 3)`, forcing `3 ∣ p`).
   - `e = 1` gives `H1`: Cunningham-2 shifts `1 + p = 2 * q` with `p % 24 = 13`.
   - `3 ≤ e` odd gives `H2`: `8 ∣ 1 + p`, so `p % 8 = 7`, which by quadratic reciprocity
     excludes `p ∣ 2 ^ a + 1`; removing the fixed `σ*(c)` prime divisors forces a strictly
     larger shift supplier `t ∈ S` with `p ∣ 1 + t`.
3. Composite odd-part shifts (`ordCompl[2] (1 + p) ≠ q`) have odd cofactor `m ≥ 3`
   coprime to `3` (from `3 ∈ T`), forcing `5 * q ≤ ordCompl[2] (1 + p)` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2

/-- Pure Cunningham-2 Mersenne shifts (`1 + p = 2 * q`, `p % 24 = 13`) avoiding a finite
odd-prime sieve. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p =>
        p % 24 = 13 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ 1 + p = 2 * q) ∧
        ∀ r ∈ T, ¬ r ∣ 1 + p)).card ≤ B

/-- Higher odd-two-power Mersenne shifts (`8 ∣ 1 + p`, `Odd v_2(1 + p)`, `1 + p = 2^e * q`)
which cannot divide `2 ^ a + 1` and are supplied by a strictly larger prime shift in `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p =>
        8 ∣ 1 + p ∧ Odd ((1 + p).factorization 2) ∧ ¬ p ∣ 2 ^ a + 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          1 + p = 2 ^ ((1 + p).factorization 2) * q) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1 + t) ∧
        ∀ r ∈ T, ¬ r ∣ 1 + p)).card ≤ B

/-- Occupied shifts with a composite odd part (`5 * q ≤ ordCompl[2] (1 + p)` and `p % 3 = 1`)
avoiding a finite odd-prime sieve. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p =>
        13 ≤ p ∧ p % 3 = 1 ∧
        (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
          q ∣ 1 + p ∧ 5 * q ≤ ordCompl[2] (1 + p)) ∧
        ∀ r ∈ T, ¬ r ∣ 1 + p)).card ≤ B

lemma two_pow_mod_three_even (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_mod_three_odd (m : ℕ) : 2 ^ (2 * m + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_mod_three_even m]

lemma mersenne_props {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hmer : ordCompl[2] (1 + q) = 1) :
    7 ≤ q ∧ q % 3 = 1 ∧ q % 8 = 7 := by
  let e := (1 + q).factorization 2
  have h2e : 2 ^ e = 1 + q := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hmer, mul_one] at hfac
    exact hfac
  have he3 : 3 ≤ e := by
    by_contra! hlt
    interval_cases e <;> norm_num at h2e <;> omega
  have he_odd : Odd e := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2dvd : 2 ∣ e := by omega
    obtain ⟨m, hm⟩ := h2dvd
    have hm2 : 2 ≤ m := by omega
    have h2m_ge4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hfactor : q = (2 ^ m - 1) * (2 ^ m + 1) := by
      have h1 : 1 ≤ 2 ^ m := by omega
      have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      rw [hm] at h2e
      zify [h1, h2] at h2e ⊢
      rw [mul_comm 2 m, pow_mul] at h2e
      linarith [show ((2 ^ m : ℤ) ^ 2 - 1) = ((2 ^ m : ℤ) - 1) * ((2 ^ m : ℤ) + 1) by ring]
    have hdvd_sub : 2 ^ m - 1 ∣ q := ⟨2 ^ m + 1, hfactor⟩
    rcases hq.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd_sub with h1 | hself
    · omega
    · have hgt : 2 ^ m - 1 < (2 ^ m - 1) * (2 ^ m + 1) :=
        lt_mul_of_one_lt_right (by omega) (by omega)
      omega
  have hq7 : 7 ≤ q := by
    have h8 : 8 ≤ 2 ^ e := calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he3
    omega
  have hq_mod3 : q % 3 = 1 := by
    obtain ⟨m, hm⟩ := he_odd
    have hmod : (1 + q) % 3 = 2 := by
      rw [← h2e, hm]
      exact two_pow_mod_three_odd m
    omega
  have hq_mod8 : q % 8 = 7 := by
    have h8dvd : 8 ∣ 1 + q := by
      rw [← h2e]
      exact pow_dvd_pow 2 he3
    obtain ⟨k, hk⟩ := h8dvd
    omega
  exact ⟨hq7, hq_mod3, hq_mod8⟩

lemma not_dvd_two_pow_add_one_of_eight_dvd {p a : ℕ} (hp : p.Prime)
    (h8 : 8 ∣ 1 + p) : ¬ p ∣ 2 ^ a + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := h8
  have h8m : p % 8 = 7 := by omega
  have h4m : p % 4 = 3 := by omega
  have hs : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr h8m)
  intro hd
  have he : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at he
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination he
  have hsq : IsSquare (-1 : ZMod p) := hneg ▸ hs.pow a
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h4m

lemma odd_two_val_of_pure_mersenne {p q : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hq3mod : q % 3 = 1) (hpure : ordCompl[2] (1 + p) = q) :
    Odd ((1 + p).factorization 2) := by
  let e := (1 + p).factorization 2
  have hfac : 2 ^ e * q = 1 + p := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [hpure] at h
    exact h
  rw [Nat.odd_iff]
  by_contra heven
  have h2dvd : 2 ∣ e := by omega
  obtain ⟨m, hm⟩ := h2dvd
  have hmod : (1 + p) % 3 = 1 := by
    rw [← hfac, hm, Nat.mul_mod, two_pow_mod_three_even m, hq3mod]
  have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have hp3 : p = 3 := (hp.dvd_iff_eq (by decide)).mp h3p
  omega

lemma cofactor_ge_five {p q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hdvd : q ∣ 1 + p) (hne : ordCompl[2] (1 + p) ≠ q) (hnot3 : ¬ 3 ∣ 1 + p) :
    5 * q ≤ ordCompl[2] (1 + p) := by
  have hcop : q.Coprime (2 ^ (1 + p).factorization 2) :=
    (hq.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide) h; omega)).pow_right _
  have hq_dvd_oc : q ∣ ordCompl[2] (1 + p) := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [← hfac] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨m, hm⟩ := hq_dvd_oc
  have hoc_odd : Odd (ordCompl[2] (1 + p)) := by
    rw [Nat.odd_iff]
    by_contra h
    have h2dvd : 2 ∣ ordCompl[2] (1 + p) := by omega
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) h2dvd
  have hm_odd : Odd m := by
    rw [hm] at hoc_odd
    exact (Nat.odd_mul.mp hoc_odd).2
  have hm_ne1 : m ≠ 1 := by
    intro h1
    apply hne
    rw [hm, h1, mul_one]
  have hm_not3 : ¬ 3 ∣ m := by
    intro h3m
    apply hnot3
    exact h3m.trans (dvd_trans ⟨q, by rw [hm, mul_comm]⟩ (Nat.ordCompl_dvd (1 + p) 2))
  have hm_mod3 : m % 3 ≠ 0 := fun h0 => hm_not3 (Nat.dvd_of_mod_eq_zero h0)
  have hm_ge5 : 5 ≤ m := by
    obtain ⟨k, hk⟩ := hm_odd
    omega
  calc 5 * q ≤ m * q := Nat.mul_le_mul_right q hm_ge5
    _ = q * m := mul_comm m q
    _ = ordCompl[2] (1 + p) := hm.symm

lemma trace_prime_supplier {a c p : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hpS : p ∈ S) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    p ∣ 2 ^ a + 1 ∨ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∨
      ∃ t ∈ S, p < t ∧ p ∣ 1 + t := by
  have hp := (hS p hpS).1
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (hS 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hbal' : ((2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
    rwa [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times ha hc] at hbal
  have hd : p ∣ ((2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))) *
      (∏ q ∈ S, (1 + q)) := by
    rw [hbal']
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpS) _
  rcases hp.dvd_mul.mp hd with hleft | hright
  · rcases hp.dvd_mul.mp hleft with hseed | hcore
    · exact Or.inl hseed
    · exact Or.inr (Or.inl hcore)
  · right; right
    obtain ⟨t, htS, hpt⟩ := (hp.prime.dvd_finsetProd_iff _).mp hright
    have ht := (hS t htS).1
    have ht2 : t ≠ 2 := by
      rintro rfl
      exact (hS 2 htS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
    have hpo := hp.odd_of_ne_two hp2
    have hto := ht.odd_of_ne_two ht2
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + t) hpt
    have hlt : p < t := by
      by_contra! h
      rcases (show p = t ∨ p = 1 + t by omega) with rfl | heq
      · exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr hpt)
      · obtain ⟨i, hi⟩ := hpo
        obtain ⟨j, hj⟩ := hto
        omega
    exact ⟨t, htS, hlt, hpt⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H1 := by
  classical
  intro h1 h2 h3 c hc hpow
  obtain ⟨T1, B1, hT1, hB1⟩ := h1 c hc hpow
  obtain ⟨T2, B2, hT2, hB2⟩ := h2 c hc hpow
  obtain ⟨T3, B3, hT3, hB3⟩ := h3 c hc hpow
  let σ := ∏ v ∈ c.primeFactors, (1 + v ^ c.factorization v)
  refine ⟨insert 3 (T1 ∪ T2 ∪ T3), σ.primeFactors.card + B1 + B2 + B3, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrU
    · exact ⟨Nat.prime_three, by decide⟩
    · rcases Finset.mem_union.mp hrU with hr12 | hr3
      · rcases Finset.mem_union.mp hr12 with hr1 | hr2
        · exact hT1 r hr1
        · exact hT2 r hr2
      · exact hT3 r hr3
  intro a S b u ha hS4 hSsub hpS hbal
  let A1 := S.filter (fun p =>
    p % 24 = 13 ∧
    (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ 1 + p = 2 * q) ∧
    ∀ r ∈ T1, ¬ r ∣ 1 + p)
  let A2 := S.filter (fun p =>
    8 ∣ 1 + p ∧ Odd ((1 + p).factorization 2) ∧ ¬ p ∣ 2 ^ a + 1 ∧
    (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
      1 + p = 2 ^ ((1 + p).factorization 2) * q) ∧
    (∃ t ∈ S, p < t ∧ p ∣ 1 + t) ∧
    ∀ r ∈ T2, ¬ r ∣ 1 + p)
  let A3 := S.filter (fun p =>
    13 ≤ p ∧ p % 3 = 1 ∧
    (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
      q ∣ 1 + p ∧ 5 * q ≤ ordCompl[2] (1 + p)) ∧
    ∀ r ∈ T3, ¬ r ∣ 1 + p)
  have hc1 : A1.card ≤ B1 := hB1 a S ha hS4 hSsub hpS hbal
  have hc2 : A2.card ≤ B2 := hB2 a S ha hS4 hSsub hpS hbal
  have hc3 : A3.card ≤ B3 := hB3 a S ha hS4 hSsub hpS hbal
  have hcover : S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
      ∀ r ∈ insert 3 (T1 ∪ T2 ∪ T3), ¬ r ∣ 1 + p) ⊆
      ((σ.primeFactors ∪ A1) ∪ A2) ∪ A3 := by
    intro p hpF
    obtain ⟨hp_in_S, ⟨q, hqF⟩, hsieve⟩ := Finset.mem_filter.mp hpF
    obtain ⟨hqS, hq3, hqmer, hqp⟩ := Finset.mem_filter.mp hqF
    have hp := (hpS p hp_in_S).1
    have hq := (hpS q hqS).1
    have hnot3 : ¬ 3 ∣ 1 + p := hsieve 3 (Finset.mem_insert_self 3 _)
    obtain ⟨hq7, hq3mod, hq8mod⟩ := mersenne_props hq hq3 hqmer
    have hp2 : p ≠ 2 := by
      have := (Finset.mem_Icc.mp (hSsub hp_in_S)).1; omega
    have h2p : 2 ∣ 1 + p := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
    have hcop2q : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
        have := (hq.dvd_iff_eq (by decide)).mp h; omega)
    have h2qp : 2 * q ∣ 1 + p := hcop2q.mul_dvd_of_dvd_of_dvd h2p hqp
    have hp13 : 13 ≤ p := by
      have := Nat.le_of_dvd (by omega : 0 < 1 + p) h2qp
      omega
    have hp3mod : p % 3 = 1 := by
      have hnot3p : p % 3 ≠ 0 := fun h => by
        have := (hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hnot3s : (1 + p) % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)
      omega
    by_cases hpure : ordCompl[2] (1 + p) = q
    · have he_odd : Odd ((1 + p).factorization 2) :=
        odd_two_val_of_pure_mersenne hp hp13 hq3mod hpure
      have hfac : 2 ^ ((1 + p).factorization 2) * q = 1 + p := by
        have h := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
        rw [hpure] at h
        exact h
      obtain ⟨k, hk⟩ := he_odd
      by_cases hk0 : k = 0
      · have he1 : (1 + p).factorization 2 = 1 := by omega
        have hp2q : 1 + p = 2 * q := by
          rw [← hfac, he1, pow_one]
        have hp24 : p % 24 = 13 := by omega
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine Finset.mem_filter.mpr ⟨hp_in_S, hp24, ⟨q, hqS, hq3, hqmer, hp2q⟩, ?_⟩
        intro r hr
        exact hsieve r (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hr)))
      · have he3 : 3 ≤ (1 + p).factorization 2 := by omega
        have h8p : 8 ∣ 1 + p := by
          rw [← hfac]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 2 he3) q
        have hnotseed : ¬ p ∣ 2 ^ a + 1 := not_dvd_two_pow_add_one_of_eight_dvd hp h8p
        rcases trace_prime_supplier (by omega : 0 < a) hc hp_in_S hpS hbal with
          hseed | hcore | hsupp
        · exact absurd hseed hnotseed
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          exact Nat.mem_primeFactors.mpr
            ⟨hp, hcore, (Finset.prod_pos fun v _ => by omega : 0 < σ).ne'⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_filter.mpr
            ⟨hp_in_S, h8p, ⟨k, hk⟩, hnotseed, ⟨q, hqS, hq3, hqmer, hfac.symm⟩, hsupp, ?_⟩
          intro r hr
          exact hsieve r (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hr)))
    · have h5q : 5 * q ≤ ordCompl[2] (1 + p) :=
        cofactor_ge_five hq hq3 hqp hpure hnot3
      refine Finset.mem_union_right _ ?_
      refine Finset.mem_filter.mpr
        ⟨hp_in_S, hp13, hp3mod, ⟨q, hqS, hq3, hqmer, hqp, h5q⟩, ?_⟩
      intro r hr
      exact hsieve r (Finset.mem_insert_of_mem (Finset.mem_union_right _ hr))
  calc (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        ∀ r ∈ insert 3 (T1 ∪ T2 ∪ T3), ¬ r ∣ 1 + p)).card
      ≤ (((σ.primeFactors ∪ A1) ∪ A2) ∪ A3).card := Finset.card_le_card hcover
    _ ≤ ((σ.primeFactors ∪ A1) ∪ A2).card + A3.card := Finset.card_union_le _ _
    _ ≤ ((σ.primeFactors ∪ A1).card + A2.card) + A3.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((σ.primeFactors.card + A1.card) + A2.card) + A3.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ σ.primeFactors.card + B1 + B2 + B3 := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2
