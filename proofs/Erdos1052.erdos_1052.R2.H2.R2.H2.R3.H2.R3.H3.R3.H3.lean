import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3.R3
-- Credit: @Greenwoodyy
-- The unitary-divisor lemmas mem_udiv .. two_dvd are copied from the merged proof
-- proofs/Erdos1052.erdos_1052.R11.H1.lean (which credits the merged reduction Erdos1052.erdos_1052.R2).

namespace OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3_H3

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


-- A unitary perfect number is even: otherwise every factor 1 + p ^ e is even, so there is one prime and 1 + p ^ e = 2 p ^ e.
theorem two_dvd (n : ℕ) (hn0 : n ≠ 0)
    (hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) : 2 ∣ n := by
  by_contra hodd
  have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    intro p hp h
    exact hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have h1 : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two (hne2 p hp)).pow
    exact ⟨k + 1, by omega⟩
  rw [Finset.prod_const, hsum] at h1
  have hk1 : n.primeFactors.card ≤ 1 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
    have h3 := h2.trans h1
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at h3
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1'
  · have h2 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h2, Finset.prod_empty] at hsum
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hpm : p ∈ n.primeFactors := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hsum hpp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpm)
    have h2 := hpr.two_le
    omega
theorem h2 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n hn
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne', hs]

theorem h3 : ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hn h
  have hd1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow
    exact ⟨k + 1, by omega⟩
  have hd2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  rw [Finset.prod_const] at hd1
  rw [h] at hd2
  have hdvd := hd1.trans hd2
  have h2n : 2 * n ≠ 0 := by omega
  have := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).mp hdvd
  rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply, Nat.prime_two.factorization_self] at this
  omega

theorem h31 : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have key : (1 + p ^ e) % 3 = (1 + (p % 3) ^ e % 3) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [key, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · rintro h hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [key] at h0
    rcases h with hp | ⟨hp, k, rfl⟩
    · rw [hp] at h0; simp at h0
    · rw [hp, ← two_mul, pow_mul, Nat.pow_mod] at h0; norm_num at h0

theorem h21 : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp h2 h
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun _ => by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
    · exact absurd ((hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0))) (by omega)
    · exact h0)
  have h4 : (1 + p ^ e) % 4 = 2 := by
    rcases h with ⟨k, rfl⟩ | hp4
    · rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [h]
      rw [this]; simp
    · rw [Nat.add_mod, Nat.pow_mod, hp4]; simp
  obtain ⟨m, hm⟩ : 2 ∣ 1 + p ^ e := by omega
  have hmodd : ¬ 2 ∣ m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [Nat.factorization_def _ Nat.prime_two, hm, padicValNat.mul (by norm_num) hm0,
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd hmodd]

theorem h22 : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e hp h2 hp4 ⟨k, hk⟩
  subst hk
  have h4 : 4 ∣ 1 + p ^ (2 * k + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod, hp4, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [Nat.factorization_def _ Nat.prime_two]
  have h4' : (2:ℕ) ^ 2 ∣ 1 + p ^ (2 * k + 1) := by simpa using h4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le (by omega)).mp h4'

theorem h11 : ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e) := by
  intro p e
  have h : Nat.Coprime 1 (p ^ e) := Nat.coprime_one_left _
  simpa [add_comm] using (Nat.coprime_add_self_left).mpr h

theorem h23 : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := by
    have : Even (2 ^ a) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact this.add_one
  refine ⟨?_, hodd⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [add_comm]
  exact fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)

theorem h32 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.factorization_mul (by omega) (Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)), Finsupp.add_apply, Finset.filter_insert]
    split_ifs with hc
    · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_of_mem_filter _ h))]
      have h3 : 3 ∣ 1 + a ^ e a := (h31 a (e a)).1 hc
      have : 1 ≤ (1 + a ^ e a).factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp h3
      omega
    · omega

theorem hiff : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔ 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n
  constructor
  · intro hn
    exact ⟨hn.2, h2 n hn⟩
  · rintro ⟨hpos, hprod⟩
    have e1 := sum_udiv_eq_sum_proper_add hpos.ne'
    rw [sum_udiv_eq_prod hpos.ne', hprod] at e1
    exact ⟨by omega, hpos⟩

theorem hdesc : ∀ n k p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i := by
  intro n k p hp
  induction k with
  | zero => intro h; exact ⟨0, le_rfl, by simpa using h⟩
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · exact ⟨k + 1, le_rfl, h1⟩
    · obtain ⟨i, hi, hd⟩ := ih h1
      exact ⟨i, by omega, hd⟩

theorem hdivmod : ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p := by
  intro n p i h
  subst h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : n - n % p = p * (n / p) := by
      have := Nat.div_add_mod n p
      omega
    rw [this, Nat.mul_div_cancel_left _ hp]

theorem hcb : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → m.factorization p ≤ m.centralBinom.factorization p) → m ∣ m.centralBinom := by
  intro m hm h
  rw [← Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem hodd2 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  have hpos := hn.2
  have hprod := h2 n hn
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := Nat.factorization_prod_pow_eq_self hpos.ne'
  have h2d := two_dvd n hpos.ne' hprod hpp
  have hv : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp h2d
  refine ⟨hv, ?_⟩
  set a := n.factorization 2
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hpos.ne'⟩
  have hdv : 1 + 2 ^ a ∣ 2 * n := hprod ▸ Finset.dvd_prod_of_mem _ h2mem
  have hsplit : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hodd : Odd (1 + 2 ^ a) := by
    have : Even (2 ^ a) := Nat.even_pow.mpr ⟨even_two, by omega⟩
    rw [add_comm]; exact this.add_one
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  rw [add_comm]
  apply hcop.dvd_of_dvd_mul_left
  rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc, hsplit]
  exact hdv

theorem hodd2' : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  obtain ⟨a, b⟩ := hodd2 n hn
  exact ⟨by omega, b⟩

theorem hodd2'' : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  obtain ⟨a, b⟩ := hodd2 n hn
  exact ⟨by omega, b⟩

theorem hmem2 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ∈ n.primeFactors ∧ (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hn
  have hpos := hn.2
  obtain ⟨hv, -⟩ := hodd2 n hn
  refine ⟨?_, h3 n hpos (h2 n hn)⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega


theorem hodd3 : ∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n _ hp
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hp
    · exact h
  exact (hodd2 n ((hiff n).2 ⟨hn, hp⟩)).2

theorem hF : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3)).card + (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  intro n hn
  have hpos : 0 < n := ((hiff n).1 hn).1
  have h := h2 n hn
  set F := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3) with hFdef
  set Q := n.primeFactors.erase 2 with hQ
  have hFQ : F ⊆ Q := by
    intro p hp
    rw [hFdef, Finset.mem_filter] at hp
    exact Finset.mem_erase.mpr ⟨hp.2.1, hp.1⟩
  have hd1 : ∏ p ∈ Q, (2 * (if p ∈ F then 2 else 1)) ∣ ∏ p ∈ Q, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    split_ifs with hpF
    · rw [hFdef, Finset.mem_filter] at hpF
      obtain ⟨_, _, he, h4⟩ := hpF
      rw [he, pow_one]
      exact ⟨(1 + p) / 4, by omega⟩
    · obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow
      exact ⟨k + 1, by omega⟩
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hFQ,
    Finset.prod_const, ← pow_add] at hd1
  have hd2 : ∏ p ∈ Q, (1 + p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  rw [h] at hd2
  have hdvd := hd1.trans hd2
  have h2n : 2 * n ≠ 0 := by omega
  have := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).mp hdvd
  rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply, Nat.prime_two.factorization_self] at this
  omega


end OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3.H3 := OMA.W2_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3_H3.hodd2
