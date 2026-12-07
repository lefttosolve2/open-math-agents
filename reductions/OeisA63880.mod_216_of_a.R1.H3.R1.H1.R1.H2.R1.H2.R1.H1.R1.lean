import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step
-- OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @Jakeybakeypants
-- The leaf is 2-adically balanced (one even exponent gives -1, the exponent 7 mod 16 gives
-- +2, exponents 1 mod 4 give 0, total +1 as required), so the 2-adic route is exhausted.
-- Three things are done here. First, primes of exponent one cancel from
-- 7 * sigma t = 10 * usigma t, so t is replaced by its powerful core d (same exponents
-- wherever the exponent is not one). Second, the core is split by its number of primes
-- besides p (even exponent) and q (exponent 7 mod 16): none, exactly one, at least two.
-- Third, the two-prime core p^(2a) q^n is refuted here by size alone: the ratio
-- sigma(x^e) / (x^e + 1) is below x / (x - 1), which forces {p, q} = {5, 7}; then
-- 5^2 * 7^n and 7^2 * 5^n are too small and 5^(2a) * 7^n, 7^(2a) * 5^n with a >= 2,
-- n >= 7 are too large. Left over: the explicit three-prime core p^(2a) q^n r^m (H1, a
-- finite-type problem: size bounds leave finitely many triples of primes) and the cores
-- with at least four primes (H2).

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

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

private theorem peel {t q : ℕ} (ho : Odd t) (hn : t.factorization q ≠ 0) :
    ∃ u : ℕ, Odd u ∧ u < t ∧ u ∣ t ∧ u.factorization q = 0 ∧
      (∀ r, r ≠ q → u.factorization r = t.factorization r) ∧
      σ 1 t = σ 1 (q ^ t.factorization q) * σ 1 u ∧
      usigma t = usigma u * (q ^ t.factorization q + 1) := by
  have hq : q.Prime := by
    by_contra h
    exact hn (Nat.factorization_eq_zero_of_not_prime t h)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ho
  obtain ⟨u, hudef⟩ : ∃ u, u = t / q ^ t.factorization q := ⟨_, rfl⟩
  have htu : q ^ t.factorization q * u = t := by
    rw [hudef]
    exact Nat.ordProj_mul_ordCompl_eq_self t q
  have hqu : ¬ q ∣ u := by
    rw [hudef]
    exact Nat.not_dvd_ordCompl hq ht0
  have hfac : u.factorization = t.factorization.erase q := by
    rw [hudef]
    exact Nat.factorization_ordCompl t q
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, mul_zero] at htu
    exact ht0 htu.symm
  have huo : Odd u := ho.of_dvd_nat (Dvd.intro_left _ htu)
  have co : (q ^ t.factorization q).Coprime u :=
    (hq.coprime_iff_not_dvd.2 hqu).pow_left _
  have hpp : IsPrimePow (q ^ t.factorization q) :=
    (isPrimePow_nat_iff _).2 ⟨q, _, hq, Nat.pos_of_ne_zero hn, rfl⟩
  have h1 : 1 < q ^ t.factorization q := Nat.one_lt_pow hn hq.one_lt
  have hs : σ 1 t = σ 1 (q ^ t.factorization q) * σ 1 u := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co, htu]
  have hus : usigma t = usigma u * (q ^ t.factorization q + 1) := by
    rw [← unitarySum (Nat.pos_of_ne_zero hu0) hpp co, mul_comm u, htu]
  have hlt : u < t :=
    calc u < q ^ t.factorization q * u :=
          lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu0) h1
      _ = t := htu
  exact ⟨u, huo, hlt, Dvd.intro_left _ htu, Nat.factorization_eq_zero_of_not_dvd hqu,
    fun r hr => by rw [hfac, Finsupp.erase_ne hr], hs, hus⟩

private theorem core : ∀ t : ℕ, Odd t → 7 * σ 1 t = 10 * usigma t →
    ∃ d : ℕ, d ∣ t ∧ 7 * σ 1 d = 10 * usigma d ∧ (∀ x, d.factorization x ≠ 1) ∧
      ∀ x, t.factorization x ≠ 1 → d.factorization x = t.factorization x := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ho heq
    by_cases hpow : ∃ x, t.factorization x = 1
    · obtain ⟨x, hx⟩ := hpow
      obtain ⟨u, huo, hlt, hut, hux, hur, hs, hus⟩ := peel ho (q := x) (by omega)
      rw [hx, pow_one] at hs hus
      have hxp : x.Prime := by
        by_contra h
        have h0 := Nat.factorization_eq_zero_of_not_prime t h
        omega
      have hsx : σ 1 x = x + 1 := by
        have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hxp
        rw [pow_one] at h
        rw [h, Finset.sum_range_succ, Finset.sum_range_one]
        ring
      rw [hs, hus, hsx] at heq
      have heq' : 7 * σ 1 u = 10 * usigma u :=
        Nat.eq_of_mul_eq_mul_left (by omega : 0 < x + 1) (by linear_combination heq)
      obtain ⟨d, hdu, hd, hd1, hdp⟩ := ih u hlt huo heq'
      refine ⟨d, hdu.trans hut, hd, hd1, fun y hy => ?_⟩
      have hyx : y ≠ x := by
        intro hyx
        rw [hyx] at hy
        exact hy hx
      rw [← hur y hyx] at hy ⊢
      exact hdp y hy
    · exact ⟨t, dvd_rfl, heq, fun x hx => hpow ⟨x, hx⟩, fun _ _ => rfl⟩

private theorem five_le {d p : ℕ} (ho : Odd d) (h3 : ¬ 3 ∣ d) (hp : d.factorization p ≠ 0) :
    p.Prime ∧ 5 ≤ p := by
  have hpp : p.Prime := by
    by_contra h
    exact hp (Nat.factorization_eq_zero_of_not_prime d h)
  have hdvd : p ∣ d := Nat.dvd_of_factorization_pos hp
  have h2 : p % 2 = 1 := Nat.odd_iff.1 (ho.of_dvd_nat hdvd)
  have h3' : p ≠ 3 := by
    intro h
    rw [h] at hdvd
    exact h3 hdvd
  have h4 := hpp.two_le
  exact ⟨hpp, by omega⟩

private theorem one {x : ℕ} (ho : Odd x) (h : ∀ y, x.factorization y = 0) : x = 1 := by
  by_contra h1
  obtain ⟨y, hy, hyx⟩ := Nat.exists_prime_and_dvd h1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at ho
  have hpos := hy.factorization_pos_of_dvd hx0 hyx
  rw [h y] at hpos
  exact lt_irrefl 0 hpos

private theorem two {d p q : ℕ} (ho : Odd d) (hpq : p ≠ q)
    (hp0 : d.factorization p ≠ 0) (hq0 : d.factorization q ≠ 0)
    (hall : ∀ x, x ≠ p → x ≠ q → d.factorization x = 0) :
    σ 1 d = σ 1 (q ^ d.factorization q) * σ 1 (p ^ d.factorization p) ∧
    usigma d = (p ^ d.factorization p + 1) * (q ^ d.factorization q + 1) := by
  obtain ⟨u, huo, -, -, huq, hur, hs, hus⟩ := peel ho hq0
  have hup : u.factorization p = d.factorization p := hur p hpq
  obtain ⟨w, hwo, -, -, hwp, hwx, hs1, hus1⟩ := peel huo (q := p) (by rw [hup]; exact hp0)
  have hw1 : w = 1 := by
    refine one hwo (fun y => ?_)
    by_cases hyp : y = p
    · rw [hyp]
      exact hwp
    · rw [hwx y hyp]
      by_cases hyq : y = q
      · rw [hyq]
        exact huq
      · rw [hur y hyq]
        exact hall y hyp hyq
  have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
  have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
  rw [hw1, e1, mul_one, hup] at hs1
  rw [hw1, e2, one_mul, hup] at hus1
  constructor
  · rw [hs, hs1]
  · rw [hus, hus1]

private theorem three {d p q r : ℕ} (ho : Odd d) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp0 : d.factorization p ≠ 0) (hq0 : d.factorization q ≠ 0)
    (hr0 : d.factorization r ≠ 0)
    (hall : ∀ x, x ≠ p → x ≠ q → x ≠ r → d.factorization x = 0) :
    σ 1 d = σ 1 (q ^ d.factorization q) *
      (σ 1 (p ^ d.factorization p) * σ 1 (r ^ d.factorization r)) ∧
    usigma d = (r ^ d.factorization r + 1) * (p ^ d.factorization p + 1) *
      (q ^ d.factorization q + 1) := by
  obtain ⟨u, huo, -, -, huq, hur, hs, hus⟩ := peel ho hq0
  have hup : u.factorization p = d.factorization p := hur p hpq
  obtain ⟨w, hwo, -, -, hwp, hwx, hs1, hus1⟩ := peel huo (q := p) (by rw [hup]; exact hp0)
  have hwr : w.factorization r = d.factorization r := by
    rw [hwx r (Ne.symm hpr), hur r (Ne.symm hqr)]
  obtain ⟨x, hxo, -, -, hxr, hxx, hs2, hus2⟩ := peel hwo (q := r) (by rw [hwr]; exact hr0)
  have hx1 : x = 1 := by
    refine one hxo (fun y => ?_)
    by_cases hyr : y = r
    · rw [hyr]
      exact hxr
    · rw [hxx y hyr]
      by_cases hyp : y = p
      · rw [hyp]
        exact hwp
      · rw [hwx y hyp]
        by_cases hyq : y = q
        · rw [hyq]
          exact huq
        · rw [hur y hyq]
          exact hall y hyp hyq hyr
  have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
  have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
  rw [hx1, e1, mul_one, hwr] at hs2
  rw [hx1, e2, one_mul, hwr] at hus2
  rw [hup] at hs1 hus1
  constructor
  · rw [hs, hs1, hs2]
  · rw [hus, hus1, hus2]

private theorem geo (u x e : ℕ) (hx : x = u + 1) :
    u * (∑ k ∈ Finset.range (e+1), x^k) + 1 = x * x^e := by
  subst hx
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    ring

private theorem small {p q S T P Q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q)
    (hS : (p-1)*S + 1 = p*P) (hT : (q-1)*T + 1 = q*Q)
    (h : 7*(S*T) = 10*((P+1)*(Q+1))) : p ≤ 7 ∧ q ≤ 7 := by
  obtain ⟨u, rfl⟩ : ∃ u, p = u+1 := ⟨p-1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, q = v+1 := ⟨q-1, by omega⟩
  rw [Nat.add_sub_cancel] at hS hT
  have l1 : u*S < (u+1)*P := by omega
  have l2 : v*T < (v+1)*Q := by omega
  have l3 : u*S*(v*T) < (u+1)*P*((v+1)*Q) := Nat.mul_lt_mul'' l1 l2
  have e1 : 10*(u*v)*((P+1)*(Q+1)) = 7*(u*S*(v*T)) := by linear_combination (u*v) * h.symm
  have hA : 10*(u*v) < 7*((u+1)*(v+1)) := by
    by_contra hcon
    have hcon' : 7*((u+1)*(v+1)) ≤ 10*(u*v) := Nat.le_of_not_lt hcon
    have k : 7*(u*S*(v*T)) < 7*(u*S*(v*T)) :=
      calc 7*(u*S*(v*T)) < 7*((u+1)*P*((v+1)*Q)) := by omega
        _ = 7*((u+1)*(v+1))*(P*Q) := by ring
        _ ≤ 10*(u*v)*(P*Q) := Nat.mul_le_mul_right _ hcon'
        _ ≤ 10*(u*v)*((P+1)*(Q+1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ P) (Nat.le_succ Q))
        _ = 7*(u*S*(v*T)) := e1
    exact lt_irrefl _ k
  have m : (u+1)*(v+1) = u*v + u + v + 1 := by ring
  rw [m] at hA
  constructor
  · by_contra hc
    have a1 : 7*v ≤ u*v := Nat.mul_le_mul_right v (by omega : 7 ≤ u)
    have a2 : u*4 ≤ u*v := Nat.mul_le_mul_left u (by omega : 4 ≤ v)
    omega
  · by_contra hc
    have a1 : u*7 ≤ u*v := Nat.mul_le_mul_left u (by omega : 7 ≤ v)
    have a2 : 4*v ≤ u*v := Nat.mul_le_mul_right v (by omega : 4 ≤ u)
    omega

private theorem lin57 {S T P Q : ℕ} (hS : 4*S+1 = 5*P) (hT : 6*T+1 = 7*Q)
    (h : 7*(S*T) = 10*((P+1)*(Q+1))) : 5*(P*Q) = 275*P + 289*Q + 233 := by
  have e3 : (4*S+1)*(6*T+1) = 5*P*(7*Q) := by rw [hS, hT]
  have e4 : 24*(S*T) + 4*S + 6*T + 1 = 35*(P*Q) := by linear_combination e3
  have e5 : 168*(S*T) = 240*(P*Q) + 240*P + 240*Q + 240 := by linear_combination 24*h
  omega

private theorem c57 {a n S T : ℕ} (ha : a ≠ 0) (hn : 7 ≤ n) (hS : 4*S+1 = 5*5^(2*a))
    (hT : 6*T+1 = 7*7^n) (h : 7*(S*T) = 10*((5^(2*a)+1)*(7^n+1))) : False := by
  have hQ : 823543 ≤ 7^n :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 7) hn)
  generalize 7^n = Q at hT h hQ
  by_cases h1 : a = 1
  · subst h1
    have e25 : 5^(2*1) = 25 := by norm_num
    rw [e25] at hS h
    obtain rfl : S = 31 := by omega
    omega
  · have hP : 625 ≤ 5^(2*a) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 5) (by omega : 4 ≤ 2*a))
    generalize 5^(2*a) = P at hS h hP
    have e := lin57 hS hT h
    have b1 : 625*Q ≤ P*Q := Nat.mul_le_mul_right Q hP
    have b2 : P*823543 ≤ P*Q := Nat.mul_le_mul_left P hQ
    omega

private theorem c75 {a n S T : ℕ} (ha : a ≠ 0) (hn : 7 ≤ n) (hS : 6*S+1 = 7*7^(2*a))
    (hT : 4*T+1 = 5*5^n) (h : 7*(S*T) = 10*((7^(2*a)+1)*(5^n+1))) : False := by
  have hQ : 78125 ≤ 5^n :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 5) hn)
  generalize 5^n = Q at hT h hQ
  by_cases h1 : a = 1
  · subst h1
    have e49 : 7^(2*1) = 49 := by norm_num
    rw [e49] at hS h
    obtain rfl : S = 57 := by omega
    omega
  · have hP : 2401 ≤ 7^(2*a) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 7) (by omega : 4 ≤ 2*a))
    generalize 7^(2*a) = P at hS h hP
    have e := lin57 hT hS (by linear_combination h)
    have b1 : Q*2401 ≤ Q*P := Nat.mul_le_mul_left Q hP
    have b2 : 78125*P ≤ Q*P := Nat.mul_le_mul_right P hQ
    omega

private theorem two_core {p q a n : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hq5 : 5 ≤ q) (hpq : p ≠ q) (ha : a ≠ 0) (hn : 7 ≤ n) :
    7 * (σ 1 (p^(2*a)) * σ 1 (q^n)) ≠ 10 * ((p^(2*a)+1) * (q^n+1)) := by
  intro h
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply_prime_pow hq] at h
  obtain ⟨hp7, hq7⟩ := small hp5 hq5 (geo (p-1) p (2*a) (by omega))
    (geo (q-1) q n (by omega)) h
  have h6 : ¬ Nat.Prime 6 := by norm_num
  have hp' : p = 5 ∨ p = 7 := by
    rcases (by omega : p = 5 ∨ p = 6 ∨ p = 7) with h1 | h1 | h1
    · exact Or.inl h1
    · rw [h1] at hp
      exact absurd hp h6
    · exact Or.inr h1
  have hq' : q = 5 ∨ q = 7 := by
    rcases (by omega : q = 5 ∨ q = 6 ∨ q = 7) with h1 | h1 | h1
    · exact Or.inl h1
    · rw [h1] at hq
      exact absurd hq h6
    · exact Or.inr h1
  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
  · exact hpq rfl
  · exact c57 ha hn (geo 4 5 (2*a) rfl) (geo 6 7 n rfl) h
  · exact c75 ha hn (geo 6 7 (2*a) rfl) (geo 4 5 n rfl) h
  · exact hpq rfl

def H1 : Prop := ∀ p q r a n m : ℕ, p.Prime → q.Prime → r.Prime → 5 ≤ p → 5 ≤ q → 5 ≤ r →
  p ≠ q → p ≠ r → q ≠ r → a ≠ 0 → n % 16 = 7 → m % 4 = 1 → m ≠ 1 →
  7 * (σ 1 (p^(2*a)) * σ 1 (q^n) * σ 1 (r^m)) ≠
    10 * ((p^(2*a)+1) * (q^n+1) * (r^m+1))

def H2 : Prop := ∀ t p q r s : ℕ, Odd t → ¬ 3 ∣ t → (∀ x, t.factorization x ≠ 1) →
  t.factorization p ≠ 0 → Even (t.factorization p) → t.factorization q % 16 = 7 →
  r ≠ s → r ≠ p → r ≠ q → s ≠ p → s ≠ q → t.factorization r ≠ 0 → t.factorization s ≠ 0 →
  (∀ x, x ≠ p → x ≠ q → t.factorization x = 0 ∨ t.factorization x % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 t p q ho h3t hp0 hpe hq7 hsh heq
  obtain ⟨d, hdt, hd, hd1, hdp⟩ := core t ho heq
  have hdo : Odd d := ho.of_dvd_nat hdt
  have h3d : ¬ 3 ∣ d := fun h => h3t (h.trans hdt)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ho
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hdo
  have hpe2 : t.factorization p % 2 = 0 := Nat.even_iff.1 hpe
  have ep : d.factorization p = t.factorization p := hdp p (by omega)
  have eqq : d.factorization q = t.factorization q := hdp q (by omega)
  rw [← ep] at hp0 hpe2
  rw [← eqq] at hq7
  have hpq : p ≠ q := by
    intro hpq
    rw [hpq] at hpe2
    omega
  have hsh' : ∀ x, x ≠ p → x ≠ q → d.factorization x = 0 ∨ d.factorization x % 4 = 1 := by
    intro x hxp hxq
    by_cases hx1 : t.factorization x = 1
    · left
      have k1 := (Nat.factorization_le_iff_dvd hd0 ht0).2 hdt x
      have k2 := hd1 x
      omega
    · rw [hdp x hx1]
      exact hsh x hxp hxq
  obtain ⟨hpP, hp5⟩ := five_le hdo h3d hp0
  obtain ⟨hqP, hq5⟩ := five_le hdo h3d (p := q) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, d.factorization p = 2*a := ⟨d.factorization p / 2, by omega⟩
  by_cases hR : ∃ r, r ≠ p ∧ r ≠ q ∧ d.factorization r ≠ 0
  · obtain ⟨r, hrp, hrq, hr0⟩ := hR
    by_cases hS : ∃ s, s ≠ p ∧ s ≠ q ∧ s ≠ r ∧ d.factorization s ≠ 0
    · obtain ⟨s, hsp, hsq, hsr, hs0⟩ := hS
      exact h2 d p q r s hdo h3d hd1 hp0 (Nat.even_iff.2 hpe2) hq7 (Ne.symm hsr) hrp hrq
        hsp hsq hr0 hs0 hsh' hd
    · have hall : ∀ x, x ≠ p → x ≠ q → x ≠ r → d.factorization x = 0 := by
        intro x hxp hxq hxr
        by_contra h0
        exact hS ⟨x, hxp, hxq, hxr, h0⟩
      obtain ⟨hsd, husd⟩ := three hdo hpq (Ne.symm hrp) (Ne.symm hrq) hp0 (by omega) hr0 hall
      obtain ⟨hrP, hr5⟩ := five_le hdo h3d hr0
      have hr4 := hsh' r hrp hrq
      rw [hsd, husd, ha] at hd
      exact h1 p q r a (d.factorization q) (d.factorization r) hpP hqP hrP hp5 hq5 hr5 hpq (Ne.symm hrp) (Ne.symm hrq)
        (by omega) hq7 (by omega) (hd1 r) (by linear_combination hd)
  · have hall : ∀ x, x ≠ p → x ≠ q → d.factorization x = 0 := by
      intro x hxp hxq
      by_contra h0
      exact hR ⟨x, hxp, hxq, h0⟩
    obtain ⟨hsd, husd⟩ := two hdo hpq hp0 (by omega) hall
    rw [hsd, husd, ha] at hd
    exact two_core (a := a) (n := d.factorization q) hpP hqP hp5 hq5 hpq (by omega) (by omega)
      (by linear_combination hd)

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
