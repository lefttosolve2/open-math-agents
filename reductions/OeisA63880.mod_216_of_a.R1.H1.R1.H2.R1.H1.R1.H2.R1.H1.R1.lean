import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step
-- OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- The step asks: no odd m with sigma m = 2 * usigma m has a prime q of exponent 16*i+15 together
-- with two different primes r, r' of even exponent (the count of factors 2 being balanced).
-- Splitting 16*i+15 further modulo 32 or 64 removes nothing: exponent 15 mod 32 at q is balanced
-- by all remaining exponents 1 mod 4, and exponent 31 mod 32 by a third even exponent.
-- New input, proved here once and for all (three_adic_law): the COMPLETE count of factors 3.
-- For a prime p and e > 0 the number of factors 3 of sigma (p^e) minus that of p^e + 1 is
--     v3 (e+1)            if p = 1 mod 3,
--     v3 (e+1) - v3 e     if p = 2 mod 3 and e is odd  (p = 2 included),
--     0                   otherwise (p = 3, or p = 2 mod 3 and e even).
-- This is exact, by lifting the exponent at 3 in both directions. Since 2 carries no factor 3,
-- every m (odd or even) with sigma m = 2 * usigma m satisfies
--     sum over primes p of the gain at p  =  sum over primes p of the loss at p,
-- the gain and the loss being the positive and the negative part above.
-- A prime loses factors 3 only if it is 2 mod 3 with exponent 3 mod 6. Hence (neutral): if no
-- such prime divides m then nothing is gained either, that is
--     no prime 1 mod 3 has exponent 2 mod 3, and no prime 2 mod 3 has exponent 5 mod 6.
-- What is left:
--   H1, some s = 2 mod 3 has exponent 3 mod 6 in m;
--   H2, the neutral case: every prime power of m has as many factors 3 in sigma as in usigma.
-- Credit: the unitary divisor decomposition is the one of reduction 1353; geom_mul and
-- the shape of the induction come from the parent reduction (its two_adic_law).

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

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

/-- The geometric sum times `k` is one less than the next power of `k+1`. -/
private theorem geom_mul (k n : ℕ) :
    (∑ i ∈ Finset.range n, (k+1)^i) * k + 1 = (k+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

/-- The exact count of factors 3 for a prime power, for every prime `p` (2 and 3 included) and
`n > 0`: `v3 (σ (p^n)) + loss p n = v3 (p^n + 1) + gain p n`, where `gain p e` is `v3 (e+1)` when
`p` is `1 mod 3`, or `2 mod 3` with `e` odd, and `loss p e` is `v3 e` when `p` is `2 mod 3` with
`e` odd (both are 0 otherwise). -/
private theorem pp3 (gain loss : ℕ → ℕ → ℕ)
    (hG : ∀ p e : ℕ, gain p e = if p % 3 = 1 ∨ (p % 3 = 2 ∧ e % 2 = 1) then padicValNat 3 (e+1) else 0)
    (hL : ∀ p e : ℕ, loss p e = if p % 3 = 2 ∧ e % 2 = 1 then padicValNat 3 e else 0)
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    padicValNat 3 (σ 1 (p^n)) + loss p n = padicValNat 3 (p^n+1) + gain p n := by
  have hpos := ArithmeticFunction.sigma_pos 1 (p^n) (pow_ne_zero n hp.ne_zero)
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hpos ⊢
  obtain ⟨k, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, (Nat.sub_add_cancel hp.pos).symm⟩
  have hk : k ≠ 0 := by
    rintro rfl
    exact hp.ne_one rfl
  have g := geom_mul k (n+1)
  have h3 : Odd 3 := by decide
  have hmod : (k+1) % 3 = 0 ∨ (k+1) % 3 = 1 ∨ (k+1) % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hd3 : 3 ∣ k+1 := Nat.dvd_of_mod_eq_zero h0
    have e1 : padicValNat 3 (∑ i ∈ Finset.range (n+1), (k+1)^i) = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun ⟨c, hc⟩ => by
        obtain ⟨d, hd⟩ := hd3.pow (show n+1 ≠ 0 by omega)
        have hck : (∑ i ∈ Finset.range (n+1), (k+1)^i) * k = 3*(c*k) := by rw [hc, mul_assoc]
        omega)
    have e2 : padicValNat 3 ((k+1)^n+1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (fun ⟨c, hc⟩ => by
        obtain ⟨d, hd⟩ := hd3.pow hn
        omega)
    have hg : gain (k+1) n = 0 := by
      rw [hG]
      rw [if_neg (by omega)]
    have hl : loss (k+1) n = 0 := by
      rw [hL]
      rw [if_neg (by omega)]
    rw [e1, e2, hg, hl]
  · have hk3 : 3 ∣ k := by omega
    have lte := padicValNat.pow_sub_pow h3 (x := k+1) (y := 1) (by omega)
      (by simpa using hk3) (by omega) (n := n+1) (by omega)
    have g' := (Nat.eq_sub_of_add_eq g).symm
    rw [one_pow, g', padicValNat.mul hpos.ne' hk, Nat.add_sub_cancel] at lte
    have hpn : (k+1)^n % 3 = 1 := by simp [Nat.pow_mod, h1]
    have e2 : padicValNat 3 ((k+1)^n+1) = 0 :=
      padicValNat.eq_zero_of_not_dvd (by omega)
    have hg : gain (k+1) n = padicValNat 3 (n+1) := by
      rw [hG]
      rw [if_pos (Or.inl h1)]
    have hl : loss (k+1) n = 0 := by
      rw [hL]
      rw [if_neg (by omega)]
    rw [e2, hg, hl]
    omega
  · have hk0 : padicValNat 3 k = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have g' := (Nat.eq_sub_of_add_eq g).symm
    have hsq : (k+1)^2 % 3 = 1 := by simp [Nat.pow_mod, h2]
    rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
    · have hpc : ((k+1)^2)^c % 3 = 1 := by
        rw [Nat.pow_mod, hsq]
        simp
      have e1 : padicValNat 3 (∑ i ∈ Finset.range (2*c+1), (k+1)^i) = 0 :=
        padicValNat.eq_zero_of_not_dvd (fun ⟨d, hd⟩ => by
          have hck : (∑ i ∈ Finset.range (2*c+1), (k+1)^i) * k = 3*(d*k) := by
            rw [hd, mul_assoc]
          have hmm := Nat.mul_mod (((k+1)^2)^c) (k+1) 3
          rw [hpc, h2] at hmm
          have hpw : (k+1)^(2*c+1) = ((k+1)^2)^c * (k+1) := by rw [pow_succ, pow_mul]
          rw [hpw] at g
          omega)
      have e2 : padicValNat 3 ((k+1)^(2*c)+1) = 0 :=
        padicValNat.eq_zero_of_not_dvd (by
          rw [pow_mul]
          omega)
      have hg : gain (k+1) (2*c) = 0 := by
        rw [hG]
        rw [if_neg (by omega)]
      have hl : loss (k+1) (2*c) = 0 := by
        rw [hL]
        rw [if_neg (by omega)]
      rw [e1, e2, hg, hl]
    · have hk2 : 3 ∣ k+1+1 := by omega
      have hfac : (k+1)^2 - 1 = k*(k+1+1) := Nat.sub_eq_of_eq_add (by ring)
      have lte1 := padicValNat.pow_sub_pow h3 (x := (k+1)^2) (y := 1)
        (Nat.one_lt_pow two_ne_zero (by omega)) (by rw [hfac]; exact hk2.mul_left k)
        (fun h => by have := Nat.prime_three.dvd_of_dvd_pow h; omega) (n := c+1) (by omega)
      rw [one_pow, ← pow_mul, show 2*(c+1) = 2*c+1+1 by ring, g', hfac,
        padicValNat.mul hpos.ne' hk, padicValNat.mul hk (show k+1+1 ≠ 0 by omega), hk0] at lte1
      have lte2 := padicValNat.pow_add_pow h3 (x := k+1) (y := 1) hk2 (by omega)
        (n := 2*c+1) ⟨c, rfl⟩
      rw [one_pow] at lte2
      have hv : padicValNat 3 (2*c+1+1) = padicValNat 3 (c+1) := by
        rw [show 2*c+1+1 = 2*(c+1) by ring, padicValNat.mul two_ne_zero (show c+1 ≠ 0 by omega),
          padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by omega), zero_add]
      have hg : gain (k+1) (2*c+1) = padicValNat 3 (2*c+1+1) := by
        rw [hG]
        rw [if_pos (Or.inr ⟨h2, by omega⟩)]
      have hl : loss (k+1) (2*c+1) = padicValNat 3 (2*c+1) := by
        rw [hL]
        rw [if_pos ⟨h2, by omega⟩]
      rw [lte2, hg, hl, hv]
      omega

/-- The exact count of factors 3 for every `m > 0`:
`v3 (σ m) + ∑ loss p e_p = v3 (usigma m) + ∑ gain p e_p`, the sums running over the primes of `m`. -/
private theorem law3 (gain loss : ℕ → ℕ → ℕ)
    (hG : ∀ p e : ℕ, gain p e = if p % 3 = 1 ∨ (p % 3 = 2 ∧ e % 2 = 1) then padicValNat 3 (e+1) else 0)
    (hL : ∀ p e : ℕ, loss p e = if p % 3 = 2 ∧ e % 2 = 1 then padicValNat 3 e else 0)
    (m : ℕ) (hm : m ≠ 0) :
    0 < usigma m ∧ padicValNat 3 (σ 1 m) + ∑ p ∈ m.primeFactors, loss p (m.factorization p)
      = padicValNat 3 (usigma m) + ∑ p ∈ m.primeFactors, gain p (m.factorization p) := by
  induction m using Nat.recOnPrimePow with
  | zero => exact absurd rfl hm
  | one =>
    have h1 : usigma 1 = 1 := by decide
    have h2 : σ 1 1 = 1 := by decide
    refine ⟨by rw [h1]; exact Nat.one_pos, ?_⟩
    rw [h1, h2]
    simp
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at hm
    have hd := Nat.factorization_eq_zero_of_not_dvd hpa
    have hfp : (p^n*a).factorization p = n := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, Finsupp.add_apply,
        Nat.factorization_pow_self hp, hd, add_zero]
    have hfs : ∀ s : ℕ, s ≠ p → (p^n*a).factorization s = a.factorization s := by
      intro s hs
      simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) ha, hp.factorization_pow,
        Finsupp.single_eq_of_ne hs]
    obtain ⟨ua, iha⟩ := ih ha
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
    have hsum : ∀ f : ℕ → ℕ → ℕ, ∑ x ∈ (p^n*a).primeFactors, f x ((p^n*a).factorization x)
        = f p n + ∑ x ∈ a.primeFactors, f x (a.factorization x) := by
      intro f
      rw [hpf, Finset.sum_union hdis, Finset.sum_singleton, hfp]
      congr 1
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hfs x (fun h => hpa (by rw [← h]; exact Nat.dvd_of_mem_primeFactors hx))]
    have hpp := pp3 gain loss hG hL hp hn.ne'
    refine ⟨?_, ?_⟩
    · rw [hus]
      exact Nat.mul_pos ua (Nat.succ_pos _)
    · rw [hσ, hus, hsum gain, hsum loss,
        padicValNat.mul (ArithmeticFunction.sigma_pos 1 (p^n) (pow_ne_zero n hp.ne_zero)).ne'
          (ArithmeticFunction.sigma_pos 1 a ha).ne',
        padicValNat.mul ua.ne' (show p^n+1 ≠ 0 by omega)]
      omega

/-- The complete 3-adic law: if `σ m = 2 * usigma m` (for any `m`, odd or even), then the factors
3 gained over the primes of `m` equal the factors 3 lost. A prime `p` of exponent `e` gains
`v3 (e+1)` when `p` is `1 mod 3`, or `2 mod 3` with `e` odd; it loses `v3 e` when `p` is `2 mod 3`
with `e` odd. -/
theorem three_adic_law {m : ℕ} (hA : A m) :
    ∑ p ∈ m.primeFactors, (if p % 3 = 1 ∨ (p % 3 = 2 ∧ m.factorization p % 2 = 1)
        then padicValNat 3 (m.factorization p + 1) else 0)
      = ∑ p ∈ m.primeFactors, (if p % 3 = 2 ∧ m.factorization p % 2 = 1 then padicValNat 3 (m.factorization p) else 0) := by
  obtain ⟨hu, h⟩ := law3 (fun p e => if p % 3 = 1 ∨ (p % 3 = 2 ∧ e % 2 = 1) then padicValNat 3 (e+1) else 0) (fun p e => if p % 3 = 2 ∧ e % 2 = 1 then padicValNat 3 e else 0)
    (fun _ _ => rfl) (fun _ _ => rfl) m hA.1.ne'
  rw [hA.2, padicValNat.mul two_ne_zero hu.ne',
    padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by omega)] at h
  omega

/-- Only a prime `2 mod 3` with exponent `3 mod 6` loses factors 3. -/
theorem loss_eq_zero {p e : ℕ} (h : ¬ (p % 3 = 2 ∧ e % 6 = 3)) :
    (if p % 3 = 2 ∧ e % 2 = 1 then padicValNat 3 e else 0) = 0 := by
  split_ifs with hc
  · exact padicValNat.eq_zero_of_not_dvd (by omega)
  · rfl

/-- A prime `1 mod 3` with exponent `2 mod 3` gains a factor 3. -/
theorem gain_one {p e : ℕ} (h1 : p % 3 = 1) (he : e % 3 = 2) :
    (if p % 3 = 1 ∨ (p % 3 = 2 ∧ e % 2 = 1) then padicValNat 3 (e+1) else 0) ≠ 0 := by
  rw [if_pos (Or.inl h1)]
  have h := (padicValNat_dvd_iff_le (p := 3) (n := 1) (show e+1 ≠ 0 by omega)).1 (by omega)
  omega

/-- A prime `2 mod 3` with exponent `5 mod 6` gains a factor 3. -/
theorem gain_two {p e : ℕ} (h2 : p % 3 = 2) (he : e % 6 = 5) :
    (if p % 3 = 1 ∨ (p % 3 = 2 ∧ e % 2 = 1) then padicValNat 3 (e+1) else 0) ≠ 0 := by
  rw [if_pos (Or.inr ⟨h2, by omega⟩)]
  have h := (padicValNat_dvd_iff_le (p := 3) (n := 1) (show e+1 ≠ 0 by omega)).1 (by omega)
  omega

/-- If no prime `2 mod 3` has exponent `3 mod 6` in `m`, then nothing is lost, so by the 3-adic
law nothing is gained: no prime `1 mod 3` has exponent `2 mod 3`, and no prime `2 mod 3` has
exponent `5 mod 6`. -/
theorem neutral {m : ℕ} (hA : A m)
    (hno : ∀ s : ℕ, ¬ (s % 3 = 2 ∧ m.factorization s % 6 = 3)) :
    (∀ p : ℕ, p % 3 = 1 → m.factorization p % 3 ≠ 2) ∧
      (∀ p : ℕ, p % 3 = 2 → m.factorization p % 6 ≠ 5) := by
  have hlaw := three_adic_law hA
  have hz := Finset.sum_eq_zero (s := m.primeFactors) (fun p _ => loss_eq_zero (hno p))
  rw [hz] at hlaw
  have hall := Finset.sum_eq_zero_iff.1 hlaw
  have hmem : ∀ p : ℕ, m.factorization p ≠ 0 → p ∈ m.primeFactors := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hp
  exact ⟨fun p h1 he => gain_one h1 he (hall p (hmem p (by omega))),
    fun p h2 he => gain_two h2 he (hall p (hmem p (by omega)))⟩

/-- Exponent `15 mod 16` at `q`, two different primes `r`, `r'` of even exponent, and a prime
`s` that is `2 mod 3` with exponent `3 mod 6` (the only kind of prime losing factors 3). -/
def H1 : Prop := ∀ m q i r r' s : ℕ, Odd m → m.factorization q = 16*i+15 → r.Prime → r ∣ m →
  Even (m.factorization r) → r'.Prime → r' ∣ m → r' ≠ r → Even (m.factorization r') →
  s % 3 = 2 → m.factorization s % 6 = 3 →
  ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) = m.primeFactors.card + 1 →
  ¬ A m

/-- Exponent `15 mod 16` at `q`, two different primes `r`, `r'` of even exponent, in the
3-adically neutral case: no prime `1 mod 3` has exponent `2 mod 3`, and no prime `2 mod 3` has
exponent `3` or `5 mod 6`. -/
def H2 : Prop := ∀ m q i r r' : ℕ, Odd m → m.factorization q = 16*i+15 → r.Prime → r ∣ m →
  Even (m.factorization r) → r'.Prime → r' ∣ m → r' ≠ r → Even (m.factorization r') →
  (∀ p : ℕ, p % 3 = 1 → m.factorization p % 3 ≠ 2) →
  (∀ p : ℕ, p % 3 = 2 → m.factorization p % 6 ≠ 3 ∧ m.factorization p % 6 ≠ 5) →
  ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) = m.primeFactors.card + 1 →
  ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro lossy balanced m q i r r' ho hq hr hrm her hr' hrm' hne her' hlaw hA
  by_cases hS : ∃ s : ℕ, s % 3 = 2 ∧ m.factorization s % 6 = 3
  · obtain ⟨s, hs3, hs6⟩ := hS
    exact lossy m q i r r' s ho hq hr hrm her hr' hrm' hne her' hs3 hs6 hlaw hA
  · have hno : ∀ s : ℕ, ¬ (s % 3 = 2 ∧ m.factorization s % 6 = 3) := fun s h => hS ⟨s, h⟩
    obtain ⟨n1, n2⟩ := neutral hA hno
    exact balanced m q i r r' ho hq hr hrm her hr' hrm' hne her' n1
      (fun p h2 => ⟨fun h => hno p ⟨h2, h⟩, n2 p h2⟩) hlaw hA

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
