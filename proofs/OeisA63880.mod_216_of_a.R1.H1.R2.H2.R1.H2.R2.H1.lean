import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2

-- Step OeisA63880.mod_216_of_a.R1.H1.R2.H2.R1.H2.R2.H1: hypothesis H1 of that reduction
-- Credit: @markgoho
-- Both divisor sums factor over the primes of d. For an odd prime power the two local factors
-- are compared by lifting the exponent at 2. The product formula for usigma (splitUnitary,
-- unitarySum, usigma_factorization) is taken from reductions/OeisA63880.mod_216_of_a.R1.H2.R2.lean.

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace OMA.A63880

-- The next two lemmas use the prime-power argument from the parent reduction.
theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) :
    unitaryDivisors (m*q) = unitaryDivisors m ∪ (unitaryDivisors m).image (· * q) := by
  have hq0 := hq.pos
  ext d
  simp only [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hcd⟩
    obtain ⟨t, ht⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ht ▸ Nat.mul_pos hm hq0)
    rw [ht, Nat.mul_div_cancel_left _ hd0] at hcd
    have hqt : q ∣ d*t := ht ▸ dvd_mul_left q m
    rcases (hcd.isPrimePow_dvd_mul hq).1 hqt with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have he : m = b*t := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      have hb : 0 < b := Nat.pos_of_mul_pos_left hd0
      exact Or.inr ⟨b, ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hb] using (Nat.coprime_mul_iff_left.1 hcd).2⟩, mul_comm ..⟩
    · have he : m = d*b := Nat.eq_of_mul_eq_mul_right hq0 (by linear_combination ht)
      subst m
      exact Or.inl ⟨⟨dvd_mul_right _ _, hm.ne'⟩, by
        simpa [Nat.mul_div_cancel_left _ hd0] using (Nat.coprime_mul_iff_right.1 hcd).2⟩
  · rintro (⟨⟨⟨t, rfl⟩, -⟩, hcd⟩ | ⟨b, ⟨⟨⟨t, rfl⟩, -⟩, hcd⟩, rfl⟩)
    · have hd := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hd] at hcd
      refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right d t) q, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
      exact hcd.mul_right (Nat.coprime_mul_iff_right.1 hc).1.symm
    · have hb := Nat.pos_of_mul_pos_right hm
      rw [Nat.mul_div_cancel_left _ hb] at hcd
      refine ⟨⟨mul_dvd_mul (dvd_mul_right b t) dvd_rfl, (Nat.mul_pos hm hq0).ne'⟩, ?_⟩
      rw [mul_right_comm b t q, Nat.mul_div_cancel_left _ (Nat.mul_pos hb hq0)]
      exact hcd.mul_left (Nat.coprime_mul_iff_right.1 hc).2

theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
    (hc : q.Coprime m) : usigma (m*q) = usigma m * (q+1) := by
  have dis : Disjoint (unitaryDivisors m) ((unitaryDivisors m).image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hd'
    have dvd : b*q ∣ m := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    exact hq.ne_one (hc.eq_one_of_dvd ((dvd_mul_left q b).trans dvd))
  unfold usigma
  rw [splitUnitary hm hq hc, Finset.sum_union dis,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h),
    ← Finset.sum_mul, mul_add, mul_one, add_comm]

theorem usigma_factorization (n : ℕ) (hn : n ≠ 0) :
    usigma n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  induction n using Nat.recOnPrimePow with
  | zero => exact (hn rfl).elim
  | one =>
    rw [Nat.primeFactors_one, Finset.prod_empty]
    decide
  | prime_pow_mul m p e hp hpm he ih =>
    have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hm : m ≠ 0 := fun h => hn (by simp [h])
    have hfac : (p ^ e * m).factorization = Finsupp.single p e + m.factorization := by
      rw [Nat.factorization_mul hpe hm, hp.factorization_pow]
    have hpnot : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
    have hset : (p ^ e * m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hpe hm, Nat.primeFactors_pow p he.ne', hp.primeFactors]
      simp
    have hq : IsPrimePow (p ^ e) := (isPrimePow_nat_iff _).2 ⟨p, e, hp, he, rfl⟩
    have hc : (p ^ e).Coprime m := (hp.coprime_iff_not_dvd.2 hpm).pow_left e
    rw [mul_comm (p ^ e) m, unitarySum hm.bot_lt hq hc, ih hm, mul_comm m (p ^ e),
      hset, Finset.prod_insert hpnot, hfac, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hpm, add_zero, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hne : q ≠ p := fun h => hpnot (h ▸ hq)
    simp [Finsupp.single_eq_of_ne hne]

def S (p k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), p ^ i

theorem S_succ (p k : ℕ) : S p (k + 1) = S p k + p ^ (k + 1) := by
  rw [S, Finset.sum_range_succ]; rfl

theorem S_zero (p : ℕ) : S p 0 = 1 := by simp [S]

theorem S_pos (p k : ℕ) : 0 < S p k := by
  induction k with
  | zero => rw [S_zero]; norm_num
  | succ k ih => rw [S_succ]; omega

theorem geo (q e : ℕ) : S (q + 1) e * q + 1 = (q + 1) ^ (e + 1) := by
  induction e with
  | zero => rw [S_zero]; ring
  | succ e ih =>
    rw [S_succ, add_mul, pow_succ (q + 1) (e + 1), ← ih]
    ring

theorem opow (q : ℕ) (hq : q % 2 = 0) (k : ℕ) : (q + 1) ^ k % 2 = 1 := by
  rw [Nat.pow_mod, show (q + 1) % 2 = 1 by omega]; simp

theorem S_par (q : ℕ) (hq : q % 2 = 0) (e : ℕ) : S (q + 1) e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => rw [S_zero]
  | succ e ih =>
    have := opow q hq (e + 1)
    rw [S_succ]; omega

theorem pow4 (q : ℕ) (hq : q % 2 = 0) (e : ℕ) (he : e % 2 = 0) : (q + 1) ^ e % 4 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 2 * j := ⟨e / 2, by omega⟩
  rw [pow_mul, Nat.pow_mod]
  have h2 : (q + 1) ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases (show (q + 1) % 4 = 1 ∨ (q + 1) % 4 = 3 by omega) with h | h <;> rw [h]
  rw [h2]; simp

theorem v_odd (n : ℕ) (h : n % 2 = 1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem v_two (n : ℕ) (h : n % 4 = 2) : padicValNat 2 n = 1 := by
  have h2 : n = 2 * (n / 2) := by omega
  rw [h2, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
    v_odd (n / 2) (by omega)]

theorem loc (q e : ℕ) (hq : q % 2 = 0) (hq0 : 0 < q) (he : 0 < e) :
    padicValNat 2 (S (q + 1) e) + 1 =
      padicValNat 2 ((q + 1) ^ e + 1) + padicValNat 2 (e + 1) := by
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · have h1 := S_par q hq e
    have h2 := pow4 q hq e h
    rw [v_odd _ (by omega), v_two _ (by omega), v_odd (e + 1) (by omega)]
  · have hA := padicValNat.pow_two_sub_pow (x := q + 1) (y := 1) (by omega)
      (by rw [Nat.add_sub_cancel]; omega) (by omega) (n := e + 1) (by omega)
      (by rw [Nat.even_iff]; omega)
    have hB := padicValNat.pow_two_sub_pow (x := q + 1) (y := 1) (by omega)
      (by rw [Nat.add_sub_cancel]; omega) (by omega) (n := 2 * e) (by omega)
      (by rw [Nat.even_iff]; omega)
    rw [one_pow, Nat.add_sub_cancel] at hA hB
    have g1 := geo q e
    have hA1 : (q + 1) ^ (e + 1) - 1 = S (q + 1) e * q := by omega
    rw [hA1, padicValNat.mul (S_pos _ _).ne' hq0.ne'] at hA
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have g2 := geo q e'
    have hB1 : (q + 1) ^ (2 * (e' + 1)) - 1 = S (q + 1) e' * q * ((q + 1) ^ (e' + 1) + 1) := by
      rw [mul_comm 2, pow_mul, ← g2]
      have : (S (q + 1) e' * q + 1) ^ 2 =
        S (q + 1) e' * q * (S (q + 1) e' * q + 1 + 1) + 1 := by ring
      omega
    have hSo := S_par q hq e'
    have hv2 : padicValNat 2 (2 * (e' + 1)) = 1 := v_two _ (by omega)
    rw [hB1, padicValNat.mul (Nat.mul_pos (S_pos _ _) hq0).ne' (by omega),
      padicValNat.mul (S_pos _ _).ne' hq0.ne', v_odd _ (by omega), hv2] at hB
    omega

theorem v2_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun p hp => hf p (Finset.mem_insert_of_mem hp)),
      ih fun p hp => hf p (Finset.mem_insert_of_mem hp)]

end OMA.A63880

open OMA.A63880 in
theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H1_R2_H2_R1_H2_R2.H1 := by
  intro d hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hσ : σ 1 d = ∏ p ∈ d.primeFactors, S p (d.factorization p) := by
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (σ 1)
      ArithmeticFunction.isMultiplicative_sigma hd0, Nat.prod_factorization_eq_prod_primeFactors]
    apply Finset.prod_congr rfl
    intro p hp
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    rfl
  rw [hσ, usigma_factorization d hd0, v2_prod _ _ (fun p _ => (S_pos _ _).ne'),
    v2_prod _ _ (fun p _ => Nat.succ_ne_zero _), Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have he : 0 < d.factorization p := hpp.factorization_pos_of_dvd hd0 hdvd
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · subst h
      have := Nat.odd_iff.mp hd
      omega
    · exact h
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hpp.two_le; omega⟩
  exact loc q _ (by omega) (by have := hpp.two_le; omega) he
