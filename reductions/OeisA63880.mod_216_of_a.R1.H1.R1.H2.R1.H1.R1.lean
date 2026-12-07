import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1 of step OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1
-- The step asks: no odd m with sigma m = 2 * usigma m has a prime q of exponent 8*j+7 together
-- with a prime r of even exponent.
-- For an odd prime p the number of factors 2 of sigma (p^e) exceeds that of p^e + 1 by
-- v2 (e+1) - 1: an even exponent loses exactly one factor, an exponent 1 mod 4 is neutral,
-- 3 mod 4 gains at least one, 7 mod 8 at least two and 15 mod 16 at least three. The equation
-- sigma m = 2 * usigma m needs a net surplus of exactly one factor 2.
-- Proved here (no_surplus): if r is the ONLY prime of even exponent, then the surplus is at
-- least two, hence the equation fails, as soon as
--   the exponent of q is 15 mod 16 (surplus at least 3 - 1), or
--   a second prime has exponent 3 mod 4 (surplus at least 2 + 1 - 1).
-- What is left:
--   H1, the Euler-like form m = q^(16*i+7) * r^(even) * (primes with exponents 1 mod 4), where the
--       2-adic balance holds exactly and gives no further information;
--   H2, at least two different primes of even exponent.
-- Credit: the unitary divisor decomposition is the one of desenyon (reduction 1353); the
-- geometric sum lemmas, odd_cofactor and peel come from the parent reduction.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1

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

/-- A geometric sum of length `a*b` splits into one of length `a` and one of length `b`. -/
private theorem geom_split (p a b : ℕ) :
    ∑ j ∈ Finset.range (a*b), p^j
      = (∑ i ∈ Finset.range a, p^i) * ∑ l ∈ Finset.range b, (p^a)^l := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    simp_rw [pow_add]
    rw [← Finset.mul_sum, pow_mul, mul_comm]

private theorem geom2 (p : ℕ) : ∑ i ∈ Finset.range 2, p^i = p+1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem geom4 (p : ℕ) : ∑ i ∈ Finset.range 4, p^i = (p+1)*(p^2+1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem geom8 (p : ℕ) :
    ∑ i ∈ Finset.range 8, p^i = (p+1)*(p^2+1)*(p^4+1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem geom16 (p : ℕ) :
    ∑ i ∈ Finset.range 16, p^i = (p+1)*(p^2+1)*(p^4+1)*(p^8+1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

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

/-- An odd exponent never loses a factor 2; an exponent `3 mod 4` gains at least one, an exponent
`7 mod 8` at least two and an exponent `15 mod 16` at least three. -/
private theorem pp_odd {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e) :
    ∃ t : ℕ, Odd t ∧ (p^e+1 ∣ t * σ 1 (p^e)) ∧
      (e % 4 = 3 → 2*(p^e+1) ∣ t * σ 1 (p^e)) ∧
      (e % 8 = 7 → 4*(p^e+1) ∣ t * σ 1 (p^e)) ∧
      (e % 16 = 15 → 8*(p^e+1) ∣ t * σ 1 (p^e)) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨a, rfl⟩ := ho
  obtain ⟨w, hw, eqn⟩ := odd_cofactor a k
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, eqn]
  refine ⟨w, hw, ?_, ?_, ?_, ?_⟩
  · rw [show 2*k+1+1 = 2*(k+1) by ring, geom_split, geom2]
    exact ⟨∑ l ∈ Finset.range (k+1), ((2*a+1)^2)^l, by ring⟩
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
    rw [show 2*(2*j+1)+1+1 = 4*(j+1) by ring, geom_split, geom4]
    exact ⟨(2*a^2+2*a+1) * ∑ l ∈ Finset.range (j+1), ((2*a+1)^4)^l, by ring⟩
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = 4*j+3 := ⟨k/4, by omega⟩
    rw [show 2*(4*j+3)+1+1 = 8*(j+1) by ring, geom_split, geom8]
    exact ⟨(2*a^2+2*a+1) * (8*a^4+16*a^3+12*a^2+4*a+1)
      * ∑ l ∈ Finset.range (j+1), ((2*a+1)^8)^l, by ring⟩
  · intro h
    obtain ⟨j, rfl⟩ : ∃ j, k = 8*j+7 := ⟨k/8, by omega⟩
    rw [show 2*(8*j+7)+1+1 = 16*(j+1) by ring, geom_split, geom16]
    exact ⟨(2*a^2+2*a+1) * (8*a^4+16*a^3+12*a^2+4*a+1)
      * (128*a^8+512*a^7+896*a^6+896*a^5+560*a^4+224*a^3+56*a^2+8*a+1)
      * ∑ l ∈ Finset.range (j+1), ((2*a+1)^16)^l, by ring⟩

/-- An even exponent loses at most one factor 2: `p^e + 1` is twice an odd number. -/
private theorem pp_even_rev {p e : ℕ} (ho : Odd p) (he : Even e) :
    ∃ t : ℕ, Odd t ∧ p^e+1 ∣ 2 * t * σ 1 (p^e) := by
  obtain ⟨k, rfl⟩ := he
  have hpk : Odd (p^k) := ho.pow
  obtain ⟨b, hb⟩ := hpk
  have h2 : p^(k+k)+1 = 2*(2*b^2+2*b+1) := by
    rw [pow_add, hb]
    ring
  rw [h2]
  exact ⟨2*b^2+2*b+1, ⟨b^2+b, by ring⟩, dvd_mul_right _ _⟩

/-- The 2-adic surplus of an odd `m` all of whose exponents are odd: `σ m` has at least as many
factors 2 as `usigma m`, at least one more if some exponent is `3 mod 4`, two more if some
exponent is `7 mod 8`, and three more if some exponent is `15 mod 16` or if one exponent is
`7 mod 8` and another one is `3 mod 4`. -/
private theorem odd_part (m : ℕ) (ho : Odd m)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → Odd (m.factorization q)) :
    ∃ t : ℕ, Odd t ∧ usigma m ∣ t * σ 1 m ∧
      (∀ s : ℕ, m.factorization s % 4 = 3 → 2 * usigma m ∣ t * σ 1 m) ∧
      (∀ s : ℕ, m.factorization s % 8 = 7 → 4 * usigma m ∣ t * σ 1 m) ∧
      (∀ s : ℕ, m.factorization s % 16 = 15 → 8 * usigma m ∣ t * σ 1 m) ∧
      (∀ s s' : ℕ, s ≠ s' → m.factorization s % 8 = 7 → m.factorization s' % 4 = 3 →
        8 * usigma m ∣ t * σ 1 m) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    exact ⟨1, by decide, by decide, fun s hs => by simp at hs, fun s hs => by simp at hs,
      fun s hs => by simp at hs, fun s s' _ hs => by simp at hs⟩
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
    have ep : Odd n := by
      have h0 := h p hp ((dvd_pow_self p hn.ne').mul_right a)
      rwa [hfp] at h0
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      have := (Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne'
      exact (Nat.not_even_iff_odd.mpr hodd.1) this
    obtain ⟨u, hu, d1, d2, d4, d8⟩ := pp_odd hp op ep
    obtain ⟨v, hv, e1, e2, e4, e8, e88⟩ := ih hodd.2 (by
      intro q hq hqa
      have hne : q ≠ p := by
        rintro rfl
        exact hpa hqa
      rw [← hfs q hne]
      exact h q hq (hqa.mul_left _))
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hσ : σ 1 (p^n*a) = σ 1 (p^n) * σ 1 a :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
    have hus : usigma (p^n*a) = usigma a * (p^n+1) := by
      rw [mul_comm (p^n) a]
      exact unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p,n,hp,hn,rfl⟩) co
    have comb : ∀ x y z : ℕ, x * y = z → x * (p^n+1) ∣ u * σ 1 (p^n) →
        y * usigma a ∣ v * σ 1 a → z * usigma (p^n*a) ∣ (u*v) * σ 1 (p^n*a) := by
      rintro x y z rfl hx hy
      rw [hσ, hus]
      convert Nat.mul_dvd_mul hx hy using 1 <;> ring
    have d1' : 1 * (p^n+1) ∣ u * σ 1 (p^n) := by
      rw [one_mul]
      exact d1
    have e1' : 1 * usigma a ∣ v * σ 1 a := by
      rw [one_mul]
      exact e1
    refine ⟨u*v, hu.mul hv, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := comb 1 1 1 rfl d1' e1'
      rwa [one_mul] at h1
    · intro s hs
      by_cases hsp : s = p
      · rw [hsp, hfp] at hs
        exact comb 2 1 2 rfl (d2 hs) e1'
      · rw [hfs s hsp] at hs
        exact comb 1 2 2 rfl d1' (e2 s hs)
    · intro s hs
      by_cases hsp : s = p
      · rw [hsp, hfp] at hs
        exact comb 4 1 4 rfl (d4 hs) e1'
      · rw [hfs s hsp] at hs
        exact comb 1 4 4 rfl d1' (e4 s hs)
    · intro s hs
      by_cases hsp : s = p
      · rw [hsp, hfp] at hs
        exact comb 8 1 8 rfl (d8 hs) e1'
      · rw [hfs s hsp] at hs
        exact comb 1 8 8 rfl d1' (e8 s hs)
    · intro s s' hne hs hs'
      by_cases hsp : s = p
      · have hs'p : s' ≠ p := fun h' => hne (hsp.trans h'.symm)
        rw [hsp, hfp] at hs
        rw [hfs s' hs'p] at hs'
        exact comb 4 2 8 rfl (d4 hs) (e2 s' hs')
      · rw [hfs s hsp] at hs
        by_cases hsp' : s' = p
        · rw [hsp', hfp] at hs'
          exact comb 2 4 8 rfl (d2 hs') (e4 s hs)
        · rw [hfs s' hsp'] at hs'
          exact comb 1 8 8 rfl d1' (e88 s s' hne hs hs')

/-- Splitting off the full power of a prime `q` dividing `m`. -/
private theorem peel {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (he : m.factorization q ≠ 0) :
    σ 1 m = σ 1 (q^m.factorization q) * σ 1 (m / q^m.factorization q) ∧
    usigma m = usigma (m / q^m.factorization q) * (q^m.factorization q + 1) := by
  have h := Nat.ordProj_mul_ordCompl_eq_self m q
  have co := (Nat.coprime_ordCompl hq hm).pow_left (m.factorization q)
  constructor
  · conv_lhs => rw [← h]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
  · conv_lhs => rw [← h, mul_comm]
    exact unitarySum (Nat.ordCompl_pos q hm)
      ((isPrimePow_nat_iff _).2 ⟨q, _, hq, Nat.pos_of_ne_zero he, rfl⟩) co

/-- If `r` is the only prime of even exponent and `q` has exponent `7 mod 8`, then `σ m` has at
least two more factors 2 than `usigma m` as soon as the exponent of `q` is `15 mod 16` or a
second prime has exponent `3 mod 4`. -/
theorem no_surplus {m q r : ℕ} (ho : Odd m) (hr : r.Prime) (hrm : r ∣ m)
    (her : Even (m.factorization r))
    (hodd : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ r → Odd (m.factorization p))
    (hq : m.factorization q % 8 = 7)
    (hx : m.factorization q % 16 = 15 ∨ ∃ s : ℕ, s ≠ q ∧ m.factorization s % 4 = 3) :
    ¬ A m := by
  intro hA
  have hm : m ≠ 0 := hA.1.ne'
  have her0 : m.factorization r ≠ 0 := (hr.factorization_pos_of_dvd hm hrm).ne'
  obtain ⟨hσ1, hu1⟩ := peel hm hr her0
  have hf1 := Nat.factorization_ordCompl m r
  have hm1 : m / r^m.factorization r ≠ 0 := (Nat.ordCompl_pos r hm).ne'
  have hqr : q ≠ r := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  have hfe : ∀ s : ℕ, s ≠ r →
      (m / r^m.factorization r).factorization s = m.factorization s := by
    intro s hs
    rw [hf1, Finsupp.erase_ne hs]
  obtain ⟨t, ht, -, -, -, d8, d88⟩ := odd_part _ (ho.of_dvd_nat (Nat.ordCompl_dvd m r)) (by
    intro p hp hpd
    have hpos := (hp.factorization_pos_of_dvd hm1 hpd).ne'
    have hpr : p ≠ r := by
      rintro rfl
      rw [hf1] at hpos
      simp at hpos
    rw [hfe p hpr]
    exact hodd p hp (hpd.trans (Nat.ordCompl_dvd m r)) hpr)
  have dt : 8 * usigma (m / r^m.factorization r) ∣ t * σ 1 (m / r^m.factorization r) := by
    rcases hx with h15 | ⟨s, hsq, hs⟩
    · exact d8 q (by rw [hfe q hqr]; exact h15)
    · have hsr : s ≠ r := by
        rintro rfl
        obtain ⟨c, hc⟩ := her
        omega
      exact d88 q s hsq.symm (by rw [hfe q hqr]; exact hq) (by rw [hfe s hsr]; exact hs)
  obtain ⟨v, hv, dv⟩ := pp_even_rev (ho.of_dvd_nat hrm) her
  have key := Nat.mul_dvd_mul dv dt
  have key2 : 2 * 2 * (2 * usigma m) ∣ v * t * 2 * σ 1 m := by
    rw [hσ1, hu1]
    convert key using 1 <;> ring
  rw [hA.2] at key2
  have hpos : 0 < 2 * usigma m := by
    rw [← hA.2]
    exact ArithmeticFunction.sigma_pos 1 m hm
  have h4 : 2 * 2 ∣ v * t * 2 := Nat.dvd_of_mul_dvd_mul_right hpos key2
  have h2 : 2 ∣ v * t := Nat.dvd_of_mul_dvd_mul_right Nat.two_pos h4
  exact (Nat.not_even_iff_odd.mpr (hv.mul ht)) (even_iff_two_dvd.mpr h2)

/-- The Euler-like form: `q` has exponent `7 mod 16`, `r` is a prime of even exponent, and every
other prime of `m` has exponent `1 mod 4`. -/
def H1 : Prop := ∀ m q i r : ℕ, Odd m → m.factorization q = 16*i+7 → r.Prime → r ∣ m →
  Even (m.factorization r) →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → m.factorization p % 4 = 1) → ¬ A m

/-- Exponent `7 mod 8` at `q` together with two different primes `r` and `r'` of even exponent. -/
def H2 : Prop := ∀ m q j r r' : ℕ, Odd m → m.factorization q = 8*j+7 → r.Prime → r ∣ m →
  Even (m.factorization r) → r'.Prime → r' ∣ m → r' ≠ r → Even (m.factorization r') → ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1.H1 := by
  intro clean multi m q j r ho hq hr hrm her hA
  by_cases hE : ∃ r' : ℕ, r'.Prime ∧ r' ∣ m ∧ r' ≠ r ∧ Even (m.factorization r')
  · obtain ⟨r', hr', hrm', hne, her'⟩ := hE
    exact multi m q j r r' ho hq hr hrm her hr' hrm' hne her' hA
  · have hodd : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ r → Odd (m.factorization p) :=
      fun p hp hpm hpr => Nat.not_even_iff_odd.mp (fun he => hE ⟨p, hp, hpm, hpr, he⟩)
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · by_cases hS : ∃ s : ℕ, s ≠ q ∧ m.factorization s % 4 = 3
      · exact no_surplus (q := q) ho hr hrm her hodd (by omega) (Or.inr hS) hA
      · refine clean m q i r ho (by omega) hr hrm her (fun p hp hpm hpq hpr => ?_) hA
        obtain ⟨c, hc⟩ := hodd p hp hpm hpr
        by_contra h1
        exact hS ⟨p, hpq, by omega⟩
    · exact no_surplus (q := q) ho hr hrm her hodd (by omega) (Or.inl (by omega)) hA

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1
