import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1.H2.R1 of step
-- OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1.H2
-- The step asks: no odd m with sigma m = 2 * usigma m has a prime q of exponent 8*j+7 together
-- with two different primes r, r' of even exponent.
-- This is not a consequence of counting factors 2: q gains v2 (8*j+8) - 1, which is at least 2,
-- the two even exponents lose one factor each, and the needed surplus of exactly one is reached,
-- for instance, by an exponent 15 mod 32 at q with all remaining exponents 1 mod 4.
-- Proved here, once and for all (two_adic_law): the COMPLETE count of factors 2. For an odd
-- prime p and e > 0,  v2 (sigma (p^e)) + 1 = v2 (p^e + 1) + v2 (e + 1)  (pp_law, both parities of
-- e), hence for every odd m
--     v2 (sigma m) + omega m = v2 (usigma m) + sum over primes p of m of v2 (e_p + 1),
-- and sigma m = 2 * usigma m forces   sum over p of v2 (e_p + 1) = omega m + 1.
-- No further information can come from comparing powers of 2, so the law is handed to both
-- remaining hypotheses as an assumption.
-- Also proved (deficit): with exponent 7 mod 16 at q, two even exponents, and no other exponent
-- 3 mod 4, the sum is at most omega m, so that configuration is impossible.
-- What is left:
--   H1, exponent 15 mod 16 at q (with r, r' and the law);
--   H2, exponent 7 mod 16 at q and a second prime s of exponent 3 mod 4 (with r, r' and the law).
-- Credit: the unitary divisor decomposition is the one of desenyon (reduction 1353); odd_geom
-- and odd_cofactor come from the ancestor reductions of this step.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H2_R1

open OeisA63880
open scoped ArithmeticFunction.sigma

private theorem splitUnitary {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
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

private theorem unitarySum {m q : ℕ} (hm : 0 < m) (hq : IsPrimePow q)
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

private theorem odd_geom {x : ℕ} (hx : Odd x) (k : ℕ) :
    Odd (∑ j ∈ Finset.range (2*k+1), x^j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    exact (ih.add_odd hx.pow).add_odd hx.pow

/-- For odd `p` and odd `e`, the cofactor of `p+1` in `p^e+1` is odd. -/
private theorem odd_cofactor (a k : ℕ) :
    ∃ w : ℕ, Odd w ∧ (2*a+1)^(2*k+1)+1 = (2*a+1+1)*w := by
  induction k with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ k ih =>
    obtain ⟨w, hw, eqn⟩ := ih
    have hle : 2*a ≤ (2*a+1)^2*w :=
      le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ hw.pos)
    have hW : (2*a+1)^2*w - 2*a + 2*a = (2*a+1)^2*w := Nat.sub_add_cancel hle
    refine ⟨(2*a+1)^2*w - 2*a,
      Nat.Odd.sub_even hle ((Odd.pow ⟨a, rfl⟩).mul hw) ⟨a, by ring⟩, ?_⟩
    apply Nat.add_right_cancel (m := (2*a+1+1)*(2*a))
    rw [← mul_add, hW]
    have h2 : (2*a+1+1) * ((2*a+1)^2*w) = (2*a+1)^2 * ((2*a+1)^(2*k+1)+1) := by
      rw [eqn]; ring
    rw [h2]
    ring


/-- The geometric sum times `k` is one less than the next power of `k+1`. -/
private theorem geom_mul (k n : ℕ) :
    (∑ i ∈ Finset.range n, (k+1)^i) * k + 1 = (k+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

/-- The exact count of factors 2 for a prime power: for an odd prime `p` and `n > 0`, the number
of factors 2 of `σ (p^n)` exceeds that of `p^n + 1` by `v2 (n+1) - 1`. -/
private theorem pp_law {p n : ℕ} (hp : p.Prime) (ho : Odd p) (hn : n ≠ 0) :
    padicValNat 2 (σ 1 (p^n)) + 1 = padicValNat 2 (p^n+1) + padicValNat 2 (n+1) := by
  have hpos := ArithmeticFunction.sigma_pos 1 (p^n) (pow_ne_zero n hp.ne_zero)
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hpos ⊢
  rcases Nat.even_or_odd n with he | he
  · obtain ⟨k, rfl⟩ := he
    have h1 : Odd (∑ i ∈ Finset.range (k+k+1), p^i) := by
      rw [← two_mul]
      exact odd_geom ho k
    obtain ⟨b, hb⟩ : Odd (p^k) := ho.pow
    have h2 : p^(k+k)+1 = 2*(2*b^2+2*b+1) := by
      rw [pow_add, hb]
      ring
    have e1 : padicValNat 2 (∑ i ∈ Finset.range (k+k+1), p^i) = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun h => by
        have := Nat.odd_iff.1 h1
        omega)
    have e2 : padicValNat 2 (p^(k+k)+1) = 1 := by
      rw [h2, padicValNat.mul two_ne_zero (show 2*b^2+2*b+1 ≠ 0 by omega), padicValNat_self,
        padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*b^2+2*b+1 by omega), Nat.add_zero]
    have e3 : padicValNat 2 (k+k+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨a, rfl⟩ := ho
    obtain ⟨w, hw, eqn⟩ := odd_cofactor a k
    have ha : a ≠ 0 := by
      rintro rfl
      exact hp.ne_one rfl
    have lte := padicValNat.pow_two_sub_pow (x := 2*a+1) (y := 1) (by omega) (by omega)
      (by omega) (n := 2*k+1+1) (by omega) ⟨k+1, by ring⟩
    have g := (Nat.eq_sub_of_add_eq (geom_mul (2*a) (2*k+1+1))).symm
    rw [one_pow, g, padicValNat.mul hpos.ne' (show 2*a ≠ 0 by omega), Nat.add_sub_cancel] at lte
    have hw2 : ¬ 2 ∣ w := fun h => by
      have := Nat.odd_iff.1 hw
      omega
    rw [eqn, padicValNat.mul (show 2*a+1+1 ≠ 0 by omega) hw.pos.ne',
      padicValNat.eq_zero_of_not_dvd hw2]
    omega

/-- The exact count of factors 2 for an odd `m`:
`v2 (σ m) + ω m = v2 (usigma m) + ∑ v2 (e_p + 1)`, the sum running over the primes of `m`. -/
private theorem law (m : ℕ) (ho : Odd m) :
    0 < usigma m ∧ padicValNat 2 (σ 1 m) + m.primeFactors.card
      = padicValNat 2 (usigma m)
        + ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    have h1 : usigma 1 = 1 := by decide
    have h2 : σ 1 1 = 1 := by decide
    refine ⟨by rw [h1]; exact Nat.one_pos, ?_⟩
    rw [h1, h2]
    simp
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hd := Nat.factorization_eq_zero_of_not_dvd hpa
    have hfp : (p^n*a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
        Nat.factorization_pow_self hp, hd, add_zero]
    have hfs : ∀ s : ℕ, s ≠ p → (p^n*a).factorization s = a.factorization s := by
      intro s hs
      simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, hp.factorization_pow,
        Finsupp.single_eq_of_ne hs]
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      have := (Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne'
      exact (Nat.not_even_iff_odd.mpr hodd.1) this
    obtain ⟨ua, iha⟩ := ih hodd.2
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hσ : σ 1 (p^n*a) = σ 1 (p^n) * σ 1 a :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
    have hus : usigma (p^n*a) = usigma a * (p^n+1) := by
      rw [mul_comm (p^n) a]
      exact unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p,n,hp,hn,rfl⟩) co
    have hpf : (p^n*a).primeFactors = {p} ∪ a.primeFactors := by
      rw [co.primeFactors_mul, Nat.primeFactors_prime_pow hn.ne' hp]
    have hdis : Disjoint ({p} : Finset ℕ) a.primeFactors :=
      Finset.disjoint_singleton_left.2 (fun h => hpa (Nat.dvd_of_mem_primeFactors h))
    have hsum : ∑ x ∈ (p^n*a).primeFactors, padicValNat 2 ((p^n*a).factorization x + 1)
        = padicValNat 2 (n+1) + ∑ x ∈ a.primeFactors, padicValNat 2 (a.factorization x + 1) := by
      rw [hpf, Finset.sum_union hdis, Finset.sum_singleton, hfp]
      congr 1
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hfs x (fun h => hpa (by rw [← h]; exact Nat.dvd_of_mem_primeFactors hx))]
    have hcard : (p^n*a).primeFactors.card = a.primeFactors.card + 1 := by
      rw [hpf, Finset.card_union_of_disjoint hdis, Finset.card_singleton, add_comm]
    have hpp := pp_law hp op hn.ne'
    refine ⟨?_, ?_⟩
    · rw [hus]
      exact Nat.mul_pos ua (Nat.succ_pos _)
    · rw [hσ, hus, hsum, hcard,
        padicValNat.mul (ArithmeticFunction.sigma_pos 1 (p^n) (pow_ne_zero n hp.ne_zero)).ne'
          (ArithmeticFunction.sigma_pos 1 a ha).ne',
        padicValNat.mul ua.ne' (show p^n+1 ≠ 0 by omega)]
      omega

/-- The complete 2-adic law: if `m` is odd and `σ m = 2 * usigma m`, then the numbers of factors 2
of the `e_p + 1`, summed over the primes `p` of `m`, add up to `ω m + 1`. Equivalently the number
of divisors of `m` contains exactly `ω m + 1` factors 2. -/
theorem two_adic_law {m : ℕ} (ho : Odd m) (hA : A m) :
    ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) = m.primeFactors.card + 1 := by
  obtain ⟨hu, h⟩ := law m ho
  rw [hA.2, padicValNat.mul two_ne_zero hu.ne', padicValNat_self] at h
  omega

/-- Three members of a finite set, one of weight 3 and two of weight 0, among members of weight
at most 1: the total weight is at most the number of members. -/
private theorem three_out {S : Finset ℕ} {v : ℕ → ℕ} {q r r' : ℕ} (hq : q ∈ S) (hr : r ∈ S)
    (hr' : r' ∈ S) (hrq : r ≠ q) (hrq' : r' ≠ q) (hne : r' ≠ r)
    (vq : v q = 3) (vr : v r = 0) (vr' : v r' = 0) (hb : ∀ x ∈ S, x ≠ q → v x ≤ 1) :
    ∑ p ∈ S, v p ≤ S.card := by
  have m1 : r ∈ S.erase q := Finset.mem_erase.2 ⟨hrq, hr⟩
  have m2 : r' ∈ (S.erase q).erase r :=
    Finset.mem_erase.2 ⟨hne, Finset.mem_erase.2 ⟨hrq', hr'⟩⟩
  have s1 := Finset.add_sum_erase S v hq
  have s2 := Finset.add_sum_erase (S.erase q) v m1
  have s3 := Finset.add_sum_erase ((S.erase q).erase r) v m2
  have c1 := Finset.card_erase_add_one hq
  have c2 := Finset.card_erase_add_one m1
  have c3 := Finset.card_erase_add_one m2
  have hb' : ∑ p ∈ ((S.erase q).erase r).erase r', v p
      ≤ (((S.erase q).erase r).erase r').card • 1 :=
    Finset.sum_le_card_nsmul _ _ 1 (fun x hx => hb x
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).1)
  rw [smul_eq_mul, mul_one] at hb'
  omega

/-- The 2-adic law fails when `q` has exponent `7 mod 16`, two different primes have even
exponents and no prime other than `q` has exponent `3 mod 4`: the sum is at most `ω m`. -/
theorem deficit {m q i r r' : ℕ} (hm : m ≠ 0) (hq : m.factorization q = 16*i+7)
    (hr : r.Prime) (hrm : r ∣ m) (her : Even (m.factorization r))
    (hr' : r'.Prime) (hrm' : r' ∣ m) (hne : r' ≠ r) (her' : Even (m.factorization r'))
    (hS : ∀ s : ℕ, s ≠ q → m.factorization s % 4 ≠ 3) :
    ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) ≤ m.primeFactors.card := by
  have hqS : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hrq : r ≠ q := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  have hrq' : r' ≠ q := by
    rintro rfl
    obtain ⟨c, hc⟩ := her'
    omega
  have vq : padicValNat 2 (m.factorization q + 1) = 3 := by
    rw [hq, show 16*i+7+1 = 2^3*(2*i+1) by ring,
      padicValNat.mul (show 2^3 ≠ 0 by norm_num) (show 2*i+1 ≠ 0 by omega),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*i+1 by omega),
      Nat.add_zero]
  have vr : padicValNat 2 (m.factorization r + 1) = 0 := by
    obtain ⟨c, hc⟩ := her
    exact padicValNat.eq_zero_of_not_dvd (by omega)
  have vr' : padicValNat 2 (m.factorization r' + 1) = 0 := by
    obtain ⟨c, hc⟩ := her'
    exact padicValNat.eq_zero_of_not_dvd (by omega)
  refine three_out (v := fun p => padicValNat 2 (m.factorization p + 1)) hqS
    (Nat.mem_primeFactors.2 ⟨hr, hrm, hm⟩) (Nat.mem_primeFactors.2 ⟨hr', hrm', hm⟩)
    hrq hrq' hne vq vr vr' (fun x _ hxq => ?_)
  show padicValNat 2 (m.factorization x + 1) ≤ 1
  have h4 := hS x hxq
  by_contra hlt
  have hd : 2^2 ∣ m.factorization x + 1 :=
    (padicValNat_dvd_iff_le (show m.factorization x + 1 ≠ 0 by omega)).2 (by omega)
  obtain ⟨c, hc⟩ := hd
  omega

/-- Exponent `15 mod 16` at `q` and two different primes `r`, `r'` of even exponent, where the
2-adic law holds. -/
def H1 : Prop := ∀ m q i r r' : ℕ, Odd m → m.factorization q = 16*i+15 → r.Prime → r ∣ m →
  Even (m.factorization r) → r'.Prime → r' ∣ m → r' ≠ r → Even (m.factorization r') →
  ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) = m.primeFactors.card + 1 →
  ¬ A m

/-- Exponent `7 mod 16` at `q`, two different primes `r`, `r'` of even exponent and a second
prime `s` of exponent `3 mod 4`, where the 2-adic law holds. -/
def H2 : Prop := ∀ m q i r r' s : ℕ, Odd m → m.factorization q = 16*i+7 → r.Prime → r ∣ m →
  Even (m.factorization r) → r'.Prime → r' ∣ m → r' ≠ r → Even (m.factorization r') →
  s ≠ q → m.factorization s % 4 = 3 →
  ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) = m.primeFactors.card + 1 →
  ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro fifteen mixed m q j r r' ho hq hr hrm her hr' hrm' hne her' hA
  have hlaw := two_adic_law ho hA
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · by_cases hS : ∃ s : ℕ, s ≠ q ∧ m.factorization s % 4 = 3
    · obtain ⟨s, hsq, hs⟩ := hS
      exact mixed m q i r r' s ho (by omega) hr hrm her hr' hrm' hne her' hsq hs hlaw hA
    · have hle := deficit (q := q) (i := i) hA.1.ne' (by omega) hr hrm her hr' hrm' hne her'
        (fun s hsq hs => hS ⟨s, hsq, hs⟩)
      omega
  · exact fifteen m q i r r' ho (by omega) hr hrm her hr' hrm' hne her' hlaw hA

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H2_R1
