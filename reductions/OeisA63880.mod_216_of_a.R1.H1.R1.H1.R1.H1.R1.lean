import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H1.R1 of step OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H1
-- The step asks: no odd m with sigma m = 2 * usigma m has a prime q of exponent 3, a prime r of
-- even exponent and a second prime s of exponent 3 mod 4.
-- The parent proved one-sided 2-adic bounds. This file proves the exact count. For an odd prime p
-- and e > 0,
--   v2 (sigma (p^e)) + 1 = v2 (p^e + 1) + v2 (e + 1)                       (pp_val),
-- so for every odd m
--   v2 (sigma m) + omega m = v2 (usigma m) + v2 (number of divisors of m)  (two_adic_count),
-- and for an odd m with sigma m = 2 * usigma m
--   sum over the primes p of m of v2 (e_p + 1) = omega m + 1               (divisor_count).
-- Consequence (tight): if r is the only prime of even exponent, the count has no slack at all:
-- the exponent of s is 3 mod 8 and every prime other than q, r, s has exponent 1 mod 4.
-- What is left is H1 (that fully pinned configuration) and H2 (two primes of even exponent).
-- Credit: the unitary divisor decomposition is the one of desenyon (reduction 1353), as reused
-- by PanPapag; odd_geom and odd_cofactor are taken from the parent reduction.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1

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

private theorem usigma_pos {m : ℕ} (hm : m ≠ 0) : 0 < usigma m := by
  unfold usigma
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, by simp [unitaryDivisors, hm], one_pos⟩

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

private theorem geom_mul (a n : ℕ) :
    (∑ i ∈ Finset.range n, (2*a+1)^i) * (2*a) + 1 = (2*a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
    ring

private theorem val_odd {w : ℕ} (hw : Odd w) : padicValNat 2 w = 0 :=
  padicValNat.eq_zero_of_not_dvd
    (fun h => (Nat.not_even_iff_odd.mpr hw) (even_iff_two_dvd.mpr h))

private theorem val_ge1 {n : ℕ} (h : 2 ∣ n + 1) : 1 ≤ padicValNat 2 (n + 1) :=
  (padicValNat_dvd_iff_le (p := 2) (n := 1) (Nat.succ_ne_zero n)).1 (by simpa using h)

private theorem val_ge2 {n : ℕ} (h : 4 ∣ n + 1) : 2 ≤ padicValNat 2 (n + 1) :=
  (padicValNat_dvd_iff_le (p := 2) (n := 2) (Nat.succ_ne_zero n)).1 (by simpa using h)

private theorem val_ge3 {n : ℕ} (h : 8 ∣ n + 1) : 3 ≤ padicValNat 2 (n + 1) :=
  (padicValNat_dvd_iff_le (p := 2) (n := 3) (Nat.succ_ne_zero n)).1 (by simpa using h)

/-- The exact 2-adic balance of one prime power: for an odd prime `p` and `e > 0`,
`v2 (σ (p^e)) + 1 = v2 (p^e + 1) + v2 (e + 1)`. -/
theorem pp_val {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) :
    padicValNat 2 (σ 1 (p^e)) + 1 = padicValNat 2 (p^e+1) + padicValNat 2 (e+1) := by
  rcases Nat.even_or_odd e with hev | hod
  · obtain ⟨k, rfl⟩ : ∃ k, e = 2*k := ⟨e/2, by obtain ⟨c, rfl⟩ := hev; omega⟩
    have h1 : Odd (σ 1 (p^(2*k))) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      exact odd_geom ho k
    obtain ⟨b, hb⟩ : Odd (p^k) := ho.pow
    have eq : p^(2*k)+1 = 2*(2*b^2+2*b+1) := by
      rw [pow_mul', hb]
      ring
    rw [val_odd h1, val_odd ⟨k, rfl⟩, eq, padicValNat.mul two_ne_zero (by omega), padicValNat_self,
      val_odd ⟨b^2+b, by ring⟩]
  · obtain ⟨k, rfl⟩ := hod
    obtain ⟨a, rfl⟩ := ho
    obtain ⟨w, hw, eqn⟩ := odd_cofactor a k
    have ha : a ≠ 0 := by
      rintro rfl
      exact hp.ne_one rfl
    have hs := ArithmeticFunction.sigma_pos 1 ((2*a+1)^(2*k+1)) (pow_ne_zero _ (by omega))
    have hsub : (2*a+1)^(2*k+1+1) - 1^(2*k+1+1) = σ 1 ((2*a+1)^(2*k+1)) * (2*a) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, one_pow, ← geom_mul a (2*k+1+1),
        Nat.add_sub_cancel]
    have lte := padicValNat.pow_two_sub_pow (x := 2*a+1) (y := 1) (n := 2*k+1+1) (by omega)
      (by omega) (by omega) (by omega) ⟨k+1, by ring⟩
    rw [hsub, padicValNat.mul hs.ne' (by omega), show 2*a+1-1 = 2*a by omega] at lte
    rw [eqn, padicValNat.mul (by omega) hw.pos.ne', val_odd hw]
    omega

/-- The exact 2-adic balance of an odd `m`:
`v2 (σ m) + ω m = v2 (usigma m) + v2 (number of divisors of m)`. -/
theorem two_adic_count (m : ℕ) (ho : Odd m) :
    padicValNat 2 (σ 1 m) + m.primeFactors.card
      = padicValNat 2 (usigma m) + padicValNat 2 (σ 0 m) := by
  induction m using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    have h1 : usigma 1 = 1 := by decide
    simp [h1]
  | prime_pow_mul a p n hp hpa hn ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at ho
    have hodd := Nat.odd_mul.mp ho
    have op : Odd p := by
      by_contra hnodd
      have := (Nat.not_odd_iff_even.mp hnodd).pow_of_ne_zero hn.ne'
      exact (Nat.not_even_iff_odd.mpr hodd.1) this
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left n
    have hpn : p^n ≠ 0 := pow_ne_zero _ hp.ne_zero
    have e1 := pp_val hp op hn.ne'
    have e2 := ih hodd.2
    have c1 : (p^n*a).primeFactors.card = a.primeFactors.card + 1 := by
      rw [Nat.primeFactors_mul hpn ha, Nat.primeFactors_prime_pow hn.ne' hp, ← Finset.insert_eq,
        Finset.card_insert_of_notMem (fun h => hpa (Nat.dvd_of_mem_primeFactors h))]
    have s1 : σ 1 (p^n*a) = σ 1 (p^n) * σ 1 a :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
    have s0 : σ 0 (p^n*a) = (n+1) * σ 0 a := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co,
        ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    have su : usigma (p^n*a) = usigma a * (p^n+1) := by
      rw [mul_comm]
      exact unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p, n, hp, hn, rfl⟩) co
    rw [s1, s0, su, c1,
      padicValNat.mul (ArithmeticFunction.sigma_pos 1 _ hpn).ne'
        (ArithmeticFunction.sigma_pos 1 _ ha).ne',
      padicValNat.mul (usigma_pos ha).ne' (Nat.add_one_ne_zero _),
      padicValNat.mul (Nat.add_one_ne_zero _) (ArithmeticFunction.sigma_pos 0 _ ha).ne']
    omega

private theorem val_prod (S : Finset ℕ) (g : ℕ → ℕ) :
    (∀ x ∈ S, g x ≠ 0) → padicValNat 2 (∏ x ∈ S, g x) = ∑ x ∈ S, padicValNat 2 (g x) := by
  refine Finset.induction_on S (fun _ => by simp) ?_
  intro x T hx ih h
  rw [Finset.prod_insert hx, Finset.sum_insert hx,
    padicValNat.mul (h x (Finset.mem_insert_self x T))
      (Finset.prod_ne_zero_iff.mpr fun y hy => h y (Finset.mem_insert_of_mem hy)),
    ih fun y hy => h y (Finset.mem_insert_of_mem hy)]

/-- The exact 2-adic count: for an odd `m` with `σ m = 2 * usigma m`, the exponents `e_p` of `m`
satisfy `∑ v2 (e_p + 1) = ω m + 1`. -/
theorem divisor_count {m : ℕ} (ho : Odd m) (hA : A m) :
    ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) = m.primeFactors.card + 1 := by
  have hm : m ≠ 0 := hA.1.ne'
  have h := two_adic_count m ho
  rw [hA.2, padicValNat.mul two_ne_zero (usigma_pos hm).ne', padicValNat_self] at h
  have hd : padicValNat 2 (σ 0 m)
      = ∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p + 1) := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm]
    exact val_prod _ _ (fun p _ => Nat.succ_ne_zero _)
  omega

/-- If the lower bounds `f q ≥ 2`, `f s ≥ 2` and `f p ≥ 1` away from `r` already add up to the
whole sum, then every bound is attained. -/
private theorem squeeze (P : Finset ℕ) (f : ℕ → ℕ) {q r s : ℕ} (hq : q ∈ P) (hr : r ∈ P)
    (hs : s ∈ P) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hsum : ∑ p ∈ P, f p = P.card + 1)
    (h1 : ∀ p ∈ P, p ≠ r → 1 ≤ f p) (hfq : 2 ≤ f q) (hfs : 2 ≤ f s) :
    ∀ p ∈ P, p ≠ r → f p = (if p = q then 1 else 0) + (if p = s then 1 else 0) + 1 := by
  have hle : ∀ p ∈ P, (if p = q then 1 else 0) + (if p = s then 1 else 0) + 1
      ≤ f p + if p = r then 1 else 0 := by
    intro p hp
    have hp1 : p = r ∨ 1 ≤ f p := by
      by_cases c : p = r
      · exact Or.inl c
      · exact Or.inr (h1 p hp c)
    split_ifs with a b c
    all_goals first | omega | (subst_vars; omega)
  have e1 : ∑ p ∈ P, (if p = q then 1 else 0) = 1 := by rw [Finset.sum_ite_eq', if_pos hq]
  have e2 : ∑ p ∈ P, (if p = s then 1 else 0) = 1 := by rw [Finset.sum_ite_eq', if_pos hs]
  have e3 : ∑ p ∈ P, (if p = r then 1 else 0) = 1 := by rw [Finset.sum_ite_eq', if_pos hr]
  have e4 : ∑ _p ∈ P, 1 = P.card := (Finset.card_eq_sum_ones P).symm
  have hsumL : ∑ p ∈ P, ((if p = q then 1 else 0) + (if p = s then 1 else 0) + 1)
      = ∑ p ∈ P, (f p + if p = r then 1 else 0) := by
    simp only [Finset.sum_add_distrib]
    rw [e1, e2, e3, e4, hsum]
    omega
  intro p hp hpr
  have := (Finset.sum_eq_sum_iff_of_le hle).1 hsumL p hp
  rw [if_neg hpr, add_zero] at this
  exact this.symm

/-- If `r` is the only prime of even exponent, the 2-adic count has no slack: the exponent of
`s` is `3 mod 8` and every prime other than `q`, `r`, `s` has exponent `1 mod 4`. -/
theorem tight {m q r s : ℕ} (ho : Odd m) (hA : A m) (hq : m.factorization q = 3)
    (hr : r.Prime) (hrm : r ∣ m) (her : Even (m.factorization r))
    (huniq : ∀ p : ℕ, p.Prime → p ∣ m → Even (m.factorization p) → p = r)
    (hsq : s ≠ q) (hs : m.factorization s % 4 = 3) :
    m.factorization s % 8 = 3 ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → p ≠ s → m.factorization p % 4 = 1 := by
  have hm : m ≠ 0 := hA.1.ne'
  have hqP : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hsP : s ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hrP : r ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hrm, hm⟩
  have hqr : q ≠ r := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  have hrs : r ≠ s := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  have hf1 : ∀ p ∈ m.primeFactors, p ≠ r → 1 ≤ padicValNat 2 (m.factorization p + 1) := by
    intro p hpP hpr
    have hp := Nat.mem_primeFactors.1 hpP
    have hodd : ¬ Even (m.factorization p) := fun h => hpr (huniq p hp.1 hp.2.1 h)
    rw [Nat.even_iff] at hodd
    exact val_ge1 (by omega)
  have key := squeeze m.primeFactors (fun p => padicValNat 2 (m.factorization p + 1)) hqP hrP hsP
    hqr hsq.symm hrs (divisor_count ho hA) hf1 (val_ge2 (by omega)) (val_ge2 (by omega))
  constructor
  · have h2 := key s hsP hrs.symm
    rw [if_neg hsq, if_pos rfl] at h2
    by_contra h8
    have := val_ge3 (n := m.factorization s) (by omega)
    omega
  · intro p hp hpm hpq hpr hps
    have h2 := key p (Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩) hpr
    rw [if_neg hpq, if_neg hps] at h2
    have hodd : ¬ Even (m.factorization p) := fun h => hpr (huniq p hp hpm h)
    rw [Nat.even_iff] at hodd
    by_contra h4
    have := val_ge2 (n := m.factorization p) (by omega)
    omega

/-- Tight case: `r` and `s` are fixed up to their residues, `m = q^3 * r^(2a) * s^(8b+3) * k`
where every prime of `k` has exponent `1 mod 4`. -/
def H1 : Prop := ∀ m q r s : ℕ, Odd m → m.factorization q = 3 → r.Prime → r ∣ m →
  Even (m.factorization r) → s ≠ q → m.factorization s % 8 = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → p ≠ s → m.factorization p % 4 = 1) → ¬ A m

/-- Two different primes of even exponent, next to `q^3` and a second prime of exponent
`3 mod 4`. -/
def H2 : Prop := ∀ m q r t s : ℕ, Odd m → m.factorization q = 3 → r.Prime → r ∣ m →
  Even (m.factorization r) → t.Prime → t ∣ m → Even (m.factorization t) → t ≠ r →
  s ≠ q → m.factorization s % 4 = 3 → ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1.H1 := by
  intro tightCase twoEven m q r s ho hq hr hrm her hsq hs hA
  by_cases hE : ∃ t : ℕ, t.Prime ∧ t ∣ m ∧ Even (m.factorization t) ∧ t ≠ r
  · obtain ⟨t, ht, htm, hte, hne⟩ := hE
    exact twoEven m q r t s ho hq hr hrm her ht htm hte hne hsq hs hA
  · have huniq : ∀ p : ℕ, p.Prime → p ∣ m → Even (m.factorization p) → p = r := by
      intro p hp hpm hpe
      by_contra hne
      exact hE ⟨p, hp, hpm, hpe, hne⟩
    obtain ⟨h8, hrest⟩ := tight ho hA hq hr hrm her huniq hsq hs
    exact tightCase m q r s ho hq hr hrm her hsq h8 hrest hA

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1
