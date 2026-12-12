import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step
-- OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @Jakeybakeypants
-- Two things are done here. First, primes of exponent one cancel from
-- 7 * sigma t = 10 * usigma t, so t is replaced by its powerful core d (same exponents
-- wherever the exponent is not one). Second, the exact 2-adic count on d: for a prime
-- power p^n dividing d exactly put c(n) = v2 (sigma (p^n)) - v2 (p^n + 1); then
-- c(n) = -1 for n even and c(n) = v2 ((n+1)/2) for n odd, and the equation forces the
-- c(n) to add up to exactly 1. With two even exponents (at p and r) and an exponent
-- 15 mod 16 (at q) this leaves: a third even exponent (H3), or exactly two even exponents,
-- the big exponent 15 mod 32 and every further exponent 1 mod 4. The latter splits into
-- the core having a fourth prime (H2) or being exactly p^(2a) r^(2b) q^n, which is stated
-- explicitly as H1 (a finite-type problem: size bounds leave finitely many triples).

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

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

private theorem geom2 (x k : ℕ) :
    ∑ i ∈ Finset.range (2*k), x^i = (x+1) * ∑ i ∈ Finset.range k, (x*x)^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private theorem geom_mod2 {x : ℕ} (hx : Odd x) (k : ℕ) :
    (∑ i ∈ Finset.range k, x^i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : x^k % 2 = 1 := Nat.odd_iff.1 hx.pow
    omega

private theorem geom_ne (x : ℕ) {k : ℕ} (hk : k ≠ 0) :
    ∑ i ∈ Finset.range k, x^i ≠ 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ j =>
    rw [Finset.sum_range_succ', pow_zero]
    omega

private theorem oddpow {p : ℕ} (hp : p % 2 = 1) (m : ℕ) :
    ∃ O, O % 2 = 1 ∧ p^(2*m+1) + 1 = (p+1) * O := by
  obtain ⟨c, rfl⟩ : ∃ c, p = 2*c+1 := ⟨p/2, by omega⟩
  induction m with
  | zero => exact ⟨1, rfl, by ring⟩
  | succ m ih =>
    obtain ⟨O, hO, h⟩ := ih
    refine ⟨O + 2*(c*(2*c+1)^(2*m+1)), by omega, ?_⟩
    linear_combination h

private theorem v_odd {n : ℕ} (h : n % 2 = 1) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

private theorem v_mul_odd {a b : ℕ} (ha : a ≠ 0) (h : b % 2 = 1) :
    padicValNat 2 (a * b) = padicValNat 2 a := by
  have e := padicValNat.mul (p := 2) ha (by omega : b ≠ 0)
  have e0 := v_odd h
  omega

private theorem v_sq {x : ℕ} (hx : x % 2 = 1) : padicValNat 2 (x*x+1) = 1 := by
  obtain ⟨c, hc⟩ : ∃ c, x*x+1 = 2*(2*c+1) := by
    obtain ⟨d, rfl⟩ : ∃ d, x = 2*d+1 := ⟨x/2, by omega⟩
    exact ⟨d*d+d, by ring⟩
  have e1 := padicValNat.mul (p := 2) (a := 2) (b := 2*c+1) (by omega) (by omega)
  have e2 := padicValNat_self (p := 2)
  have e3 := v_odd (n := 2*c+1) (by omega)
  rw [hc]
  omega

private theorem v_ge {j c k : ℕ} (hk : k = 2^c) (hj : j ≠ 0) (h : j % k = 0) :
    c ≤ padicValNat 2 j := by
  subst hk
  exact (padicValNat_dvd_iff_le (p := 2) hj).1 (Nat.dvd_of_mod_eq_zero h)

private theorem geomval : ∀ j : ℕ, j ≠ 0 → ∀ x : ℕ, x % 2 = 1 →
    padicValNat 2 (∑ i ∈ Finset.range (2*j), x^i) =
      padicValNat 2 (x+1) + padicValNat 2 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj x hx
    have hodd : Odd x := Nat.odd_iff.2 hx
    have hx0 : x + 1 ≠ 0 := Nat.succ_ne_zero x
    rw [geom2]
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · have hm : m ≠ 0 := by omega
      have hxx : (x*x) % 2 = 1 := Nat.odd_iff.1 (hodd.mul hodd)
      have hG0 : ∑ i ∈ Finset.range (2*m), (x*x)^i ≠ 0 := geom_ne _ (by omega)
      have e1 := ih m (by omega) hm (x*x) hxx
      have e2 := padicValNat.mul (p := 2) hx0 hG0
      have e3 := v_sq hx
      have e4 := padicValNat.mul (p := 2) (a := 2) (b := m) (by omega) hm
      have e5 := padicValNat_self (p := 2)
      omega
    · have hG : (∑ i ∈ Finset.range (2*m+1), (x*x)^i) % 2 = 1 := by
        have := geom_mod2 (hodd.mul hodd) (2*m+1)
        omega
      have e1 := v_mul_odd hx0 hG
      have e2 := v_odd (n := 2*m+1) (by omega)
      omega

private theorem pp_val {p : ℕ} (hp : p % 2 = 1) {n : ℕ} (hn : n ≠ 0) :
    (n % 2 = 0 →
      padicValNat 2 (p^n+1) = padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) + 1) ∧
    (n % 2 = 1 →
      padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) =
        padicValNat 2 (p^n+1) + padicValNat 2 ((n+1)/2)) := by
  have hodd : Odd p := Nat.odd_iff.2 hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j*2 := ⟨n/2, by omega⟩
    have hs : (∑ k ∈ Finset.range (j*2+1), p^k) % 2 = 1 := by
      have := geom_mod2 hodd (j*2+1)
      omega
    have hpj : p^j % 2 = 1 := Nat.odd_iff.1 hodd.pow
    obtain ⟨d, hd⟩ : ∃ d, p^j = 2*d+1 := ⟨p^j/2, by omega⟩
    have he : p^(j*2) + 1 = 2*(2*(d*d+d)+1) := by
      rw [pow_mul, hd]
      ring
    have e1 := v_odd hs
    have e2 := padicValNat.mul (p := 2) (a := 2) (b := 2*(d*d+d)+1) (by omega) (by omega)
    have e3 := padicValNat_self (p := 2)
    have e4 := v_odd (n := 2*(d*d+d)+1) (by omega)
    rw [he]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp m
    have hp1 : p + 1 ≠ 0 := Nat.succ_ne_zero p
    have e := geomval (m+1) (Nat.succ_ne_zero m) p hp
    rw [hu, v_mul_odd hp1 hO, show 2*m+1+1 = 2*(m+1) by omega,
      show 2*(m+1)/2 = m+1 by omega]
    exact e

private theorem peel {t q : ℕ} (ho : Odd t) (hn : t.factorization q ≠ 0) :
    ∃ u a b : ℕ, Odd u ∧ u < t ∧ u ∣ t ∧ u.factorization q = 0 ∧
      (∀ r, r ≠ q → u.factorization r = t.factorization r) ∧
      σ 1 t = σ 1 (q ^ t.factorization q) * σ 1 u ∧
      usigma t = usigma u * (q ^ t.factorization q + 1) ∧
      padicValNat 2 (σ 1 t) = a + padicValNat 2 (σ 1 u) ∧
      padicValNat 2 (usigma t) = b + padicValNat 2 (usigma u) ∧
      (t.factorization q % 2 = 0 → b = a + 1) ∧
      (t.factorization q % 2 = 1 → b ≤ a) ∧
      (t.factorization q % 4 = 3 → b + 1 ≤ a) ∧
      (t.factorization q % 16 = 15 → b + 3 ≤ a) ∧
      (t.factorization q % 32 = 31 → b + 4 ≤ a) := by
  have hq : q.Prime := by
    by_contra h
    exact hn (Nat.factorization_eq_zero_of_not_prime t h)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact absurd ho (by decide)
  have hqo : q % 2 = 1 :=
    Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_factorization_pos hn))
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
  have hs1 : σ 1 (q ^ t.factorization q) ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)).ne'
  have hs2 : σ 1 u ≠ 0 := (ArithmeticFunction.sigma_pos 1 u hu0).ne'
  have hu1 : usigma u ≠ 0 :=
    (OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos (Nat.pos_of_ne_zero hu0)).ne'
  have hu2 : q ^ t.factorization q + 1 ≠ 0 := Nat.succ_ne_zero _
  have hv : padicValNat 2 (σ 1 t) =
      padicValNat 2 (∑ k ∈ Finset.range (t.factorization q + 1), q^k)
        + padicValNat 2 (σ 1 u) := by
    rw [hs, padicValNat.mul (p := 2) hs1 hs2,
      ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have hvu : padicValNat 2 (usigma t) =
      padicValNat 2 (q ^ t.factorization q + 1) + padicValNat 2 (usigma u) := by
    rw [hus, padicValNat.mul (p := 2) hu1 hu2]
    exact add_comm _ _
  obtain ⟨l0, l1⟩ := pp_val hqo hn
  have hlt : u < t :=
    calc u < q ^ t.factorization q * u :=
          lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu0) h1
      _ = t := htu
  have hj : (t.factorization q + 1) / 2 ≠ 0 := by omega
  refine ⟨u, padicValNat 2 (∑ k ∈ Finset.range (t.factorization q + 1), q^k),
    padicValNat 2 (q ^ t.factorization q + 1), huo, hlt, Dvd.intro_left _ htu,
    Nat.factorization_eq_zero_of_not_dvd hqu,
    fun r hr => by rw [hfac, Finsupp.erase_ne hr], hs, hus, hv, hvu, l0, ?_, ?_, ?_, ?_⟩
  · intro h
    have e := l1 h
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 1) (k := 2) (by norm_num) hj (by omega)
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 3) (k := 8) (by norm_num) hj (by omega)
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 4) (k := 16) (by norm_num) hj (by omega)
    omega

private theorem balance (t : ℕ) : Odd t →
    (∀ q, t.factorization q % 2 = 0 → t.factorization q = 0) →
    padicValNat 2 (usigma t) ≤ padicValNat 2 (σ 1 t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ho h
    by_cases h1 : t = 1
    · subst h1
      have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
      have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
      have e : padicValNat 2 (usigma 1) = padicValNat 2 (σ 1 1) := by rw [e1, e2]
      exact e.le
    · obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd h1
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact absurd ho (by decide)
      have hn : t.factorization q ≠ 0 := (hq.factorization_pos_of_dvd ht0 hqt).ne'
      obtain ⟨u, a, b, huo, hlt, -, huq, hur, -, -, hs, hus, -, c1, -⟩ := peel ho hn
      have hu : ∀ r, u.factorization r % 2 = 0 → u.factorization r = 0 := by
        intro r hx
        by_cases hr : r = q
        · rw [hr]
          exact huq
        · rw [hur r hr] at hx ⊢
          exact h r hx
      have k1 := ih u hlt huo hu
      have k2 := h q
      have k3 := c1 (by omega)
      omega

private theorem key {t : ℕ} (ht : t ≠ 0) (h : 7 * σ 1 t = 10 * usigma t) :
    padicValNat 2 (σ 1 t) = padicValNat 2 (usigma t) + 1 := by
  have hs : σ 1 t ≠ 0 := (ArithmeticFunction.sigma_pos 1 t ht).ne'
  have hu : usigma t ≠ 0 :=
    (OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_pos (Nat.pos_of_ne_zero ht)).ne'
  have hu5 : 5 * usigma t ≠ 0 := by omega
  have e := congrArg (padicValNat 2) h
  rw [padicValNat.mul (p := 2) (a := 7) (by omega) hs,
    show 10 * usigma t = 2 * (5 * usigma t) by omega,
    padicValNat.mul (p := 2) (a := 2) (by omega) hu5,
    padicValNat.mul (p := 2) (a := 5) (by omega) hu,
    padicValNat_self (p := 2), v_odd (n := 7) rfl, v_odd (n := 5) rfl] at e
  omega

private theorem core : ∀ t : ℕ, Odd t → 7 * σ 1 t = 10 * usigma t →
    ∃ d : ℕ, d ∣ t ∧ 7 * σ 1 d = 10 * usigma d ∧ (∀ x, d.factorization x ≠ 1) ∧
      ∀ x, t.factorization x ≠ 1 → d.factorization x = t.factorization x := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ho heq
    by_cases hpow : ∃ x, t.factorization x = 1
    · obtain ⟨x, hx⟩ := hpow
      obtain ⟨u, a, b, huo, hlt, hut, hux, hur, hs, hus, -⟩ := peel ho (q := x) (by omega)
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

private theorem shape {d p r q : ℕ} (ho : Odd d) (hpr : p ≠ r)
    (hp0 : d.factorization p ≠ 0) (hpe : d.factorization p % 2 = 0)
    (hr0 : d.factorization r ≠ 0) (hre : d.factorization r % 2 = 0)
    (hq : d.factorization q % 16 = 15) (heq : 7 * σ 1 d = 10 * usigma d) :
    (∃ s, s ≠ p ∧ s ≠ r ∧ d.factorization s ≠ 0 ∧ d.factorization s % 2 = 0) ∨
    (d.factorization q % 32 = 15 ∧
      ∀ x, x ≠ p → x ≠ r → x ≠ q → d.factorization x = 0 ∨ d.factorization x % 4 = 1) := by
  by_cases hE : ∃ s, s ≠ p ∧ s ≠ r ∧ d.factorization s ≠ 0 ∧ d.factorization s % 2 = 0
  · exact Or.inl hE
  right
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at ho
    exact absurd ho (by decide)
  have hD := key hd0 heq
  have hpq : p ≠ q := by
    intro h
    rw [h] at hpe
    omega
  have hrq : r ≠ q := by
    intro h
    rw [h] at hre
    omega
  have hall : ∀ x, x ≠ p → x ≠ r → d.factorization x % 2 = 0 → d.factorization x = 0 := by
    intro x hxp hxr hx
    by_contra h0
    exact hE ⟨x, hxp, hxr, h0, hx⟩
  obtain ⟨u, a, b, huo, -, -, huq, hur, -, -, hs, hus, -, -, -, c15, c31⟩ :=
    peel ho (q := q) (by omega)
  have hup : u.factorization p = d.factorization p := hur p hpq
  obtain ⟨w, a1, b1, hwo, -, -, hwp, hwx, -, -, hs1, hus1, c01, -⟩ :=
    peel huo (q := p) (by rw [hup]; exact hp0)
  have k0 := c01 (by rw [hup]; exact hpe)
  have hwr : w.factorization r = d.factorization r := by
    rw [hwx r (Ne.symm hpr), hur r hrq]
  obtain ⟨x, a2, b2, hxo, -, -, hxr, hxx, -, -, hs2, hus2, c02, -⟩ :=
    peel hwo (q := r) (by rw [hwr]; exact hr0)
  have k2 := c02 (by rw [hwr]; exact hre)
  have hxd : ∀ y, y ≠ p → y ≠ r → y ≠ q → x.factorization y = d.factorization y := by
    intro y hyp hyr hyq
    rw [hxx y hyr, hwx y hyp, hur y hyq]
  have hxp : x.factorization p = 0 := by
    rw [hxx p hpr]
    exact hwp
  have hxq : x.factorization q = 0 := by
    rw [hxx q (Ne.symm hrq), hwx q (Ne.symm hpq)]
    exact huq
  have hxe : ∀ y, x.factorization y % 2 = 0 → x.factorization y = 0 := by
    intro y hy
    by_cases hyp : y = p
    · rw [hyp]
      exact hxp
    · by_cases hyr : y = r
      · rw [hyr]
        exact hxr
      · by_cases hyq : y = q
        · rw [hyq]
          exact hxq
        · rw [hxd y hyp hyr hyq] at hy ⊢
          exact hall y hyp hyr hy
  have k1 := balance x hxo hxe
  have k15 := c15 hq
  refine ⟨?_, fun y hyp hyr hyq => ?_⟩
  · by_contra h
    have k31 := c31 (by omega)
    omega
  · by_contra hcon
    have hye := hall y hyp hyr
    have hxy : x.factorization y = d.factorization y := hxd y hyp hyr hyq
    obtain ⟨z, a3, b3, hzo, -, -, hzy, hzz, -, -, hs3, hus3, -, -, c33, -⟩ :=
      peel hxo (q := y) (by rw [hxy]; omega)
    have hze : ∀ v, z.factorization v % 2 = 0 → z.factorization v = 0 := by
      intro v hv
      by_cases hvy : v = y
      · rw [hvy]
        exact hzy
      · rw [hzz v hvy] at hv ⊢
        exact hxe v hv
    have k3 := balance z hzo hze
    have k33 := c33 (by rw [hxy]; omega)
    omega

private theorem three {d p r q : ℕ} (ho : Odd d) (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q)
    (hp0 : d.factorization p ≠ 0) (hr0 : d.factorization r ≠ 0)
    (hq0 : d.factorization q ≠ 0)
    (hall : ∀ x, x ≠ p → x ≠ r → x ≠ q → d.factorization x = 0) :
    σ 1 d = σ 1 (q ^ d.factorization q) *
      (σ 1 (p ^ d.factorization p) * σ 1 (r ^ d.factorization r)) ∧
    usigma d = (r ^ d.factorization r + 1) * (p ^ d.factorization p + 1) *
      (q ^ d.factorization q + 1) := by
  obtain ⟨u, a, b, huo, -, -, huq, hur, hs, hus, -⟩ := peel ho hq0
  have hup : u.factorization p = d.factorization p := hur p hpq
  obtain ⟨w, a1, b1, hwo, -, -, hwp, hwx, hs1, hus1, -⟩ :=
    peel huo (q := p) (by rw [hup]; exact hp0)
  have hwr : w.factorization r = d.factorization r := by
    rw [hwx r (Ne.symm hpr), hur r hrq]
  obtain ⟨x, a2, b2, hxo, -, -, hxr, hxx, hs2, hus2, -⟩ :=
    peel hwo (q := r) (by rw [hwr]; exact hr0)
  have hx1 : x = 1 := by
    by_contra h1
    obtain ⟨y, hy, hyx⟩ := Nat.exists_prime_and_dvd h1
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxo
      exact absurd hxo (by decide)
    have hpos := hy.factorization_pos_of_dvd hx0 hyx
    by_cases hyr : y = r
    · rw [hyr, hxr] at hpos
      exact lt_irrefl 0 hpos
    · rw [hxx y hyr] at hpos
      by_cases hyp : y = p
      · rw [hyp, hwp] at hpos
        exact lt_irrefl 0 hpos
      · rw [hwx y hyp] at hpos
        by_cases hyq : y = q
        · rw [hyq, huq] at hpos
          exact lt_irrefl 0 hpos
        · rw [hur y hyq, hall y hyp hyr hyq] at hpos
          exact lt_irrefl 0 hpos
  rw [hx1] at hs2 hus2
  have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
  have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
  rw [e1, mul_one, hwr] at hs2
  rw [e2, one_mul, hwr] at hus2
  rw [hup] at hs1 hus1
  constructor
  · rw [hs, hs1, hs2]
  · rw [hus, hus1, hus2]

def H1 : Prop := ∀ p r q a b n : ℕ, p.Prime → r.Prime → q.Prime → 5 ≤ p → p < r → 5 ≤ q →
  q ≠ p → q ≠ r → a ≠ 0 → b ≠ 0 → n % 32 = 15 →
  7 * (σ 1 (p^(2*a)) * σ 1 (r^(2*b)) * σ 1 (q^n)) ≠
    10 * ((p^(2*a)+1) * (r^(2*b)+1) * (q^n+1))

def H2 : Prop := ∀ t p r q s : ℕ, Odd t → ¬ 3 ∣ t → (∀ x, t.factorization x ≠ 1) → p ≠ r →
  t.factorization p ≠ 0 → Even (t.factorization p) → t.factorization r ≠ 0 →
  Even (t.factorization r) → t.factorization q % 32 = 15 → s ≠ p → s ≠ r → s ≠ q →
  t.factorization s ≠ 0 →
  (∀ x, x ≠ p → x ≠ r → x ≠ q → t.factorization x = 0 ∨ t.factorization x % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

def H3 : Prop := ∀ t p r s q : ℕ, Odd t → ¬ 3 ∣ t → (∀ x, t.factorization x ≠ 1) → p ≠ r →
  p ≠ s → r ≠ s → t.factorization p ≠ 0 → Even (t.factorization p) →
  t.factorization r ≠ 0 → Even (t.factorization r) → t.factorization s ≠ 0 →
  Even (t.factorization s) → t.factorization q % 16 = 15 → 7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 t p r q ho h3t hpr hp0 hpe hr0 hre hq15 heq
  obtain ⟨d, hdt, hd, hd1, hdp⟩ := core t ho heq
  have hdo : Odd d := ho.of_dvd_nat hdt
  have h3d : ¬ 3 ∣ d := fun h => h3t (h.trans hdt)
  have hpe2 : t.factorization p % 2 = 0 := Nat.even_iff.1 hpe
  have hre2 : t.factorization r % 2 = 0 := Nat.even_iff.1 hre
  have ep : d.factorization p = t.factorization p := hdp p (by omega)
  have er : d.factorization r = t.factorization r := hdp r (by omega)
  have eqq : d.factorization q = t.factorization q := hdp q (by omega)
  rw [← ep] at hp0 hpe2
  rw [← er] at hr0 hre2
  rw [← eqq] at hq15
  have hpq : p ≠ q := by
    intro hpq
    rw [hpq] at hpe2
    omega
  have hrq : r ≠ q := by
    intro hrq
    rw [hrq] at hre2
    omega
  rcases shape hdo hpr hp0 hpe2 hr0 hre2 hq15 hd with ⟨s, hsp, hsr, hs0, hse⟩ | ⟨hq32, hsh⟩
  · exact h3 d p r s q hdo h3d hd1 hpr (Ne.symm hsp) (Ne.symm hsr) hp0 (Nat.even_iff.2 hpe2)
      hr0 (Nat.even_iff.2 hre2) hs0 (Nat.even_iff.2 hse) hq15 hd
  · by_cases hS : ∃ s, s ≠ p ∧ s ≠ r ∧ s ≠ q ∧ d.factorization s ≠ 0
    · obtain ⟨s, hsp, hsr, hsq, hs0⟩ := hS
      exact h2 d p r q s hdo h3d hd1 hpr hp0 (Nat.even_iff.2 hpe2) hr0 (Nat.even_iff.2 hre2)
        hq32 hsp hsr hsq hs0 hsh hd
    · have hall : ∀ x, x ≠ p → x ≠ r → x ≠ q → d.factorization x = 0 := by
        intro x hxp hxr hxq
        by_contra h0
        exact hS ⟨x, hxp, hxr, hxq, h0⟩
      obtain ⟨hsd, husd⟩ := three hdo hpr hpq hrq hp0 hr0 (by omega) hall
      obtain ⟨hpP, hp5⟩ := five_le hdo h3d hp0
      obtain ⟨hrP, hr5⟩ := five_le hdo h3d hr0
      obtain ⟨hqP, hq5⟩ := five_le hdo h3d (p := q) (by omega)
      obtain ⟨a, ha⟩ : ∃ a, d.factorization p = 2*a := ⟨d.factorization p / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, d.factorization r = 2*b := ⟨d.factorization r / 2, by omega⟩
      rw [hsd, husd, ha, hb] at hd
      rw [ha] at hp0
      rw [hb] at hr0
      rcases lt_or_gt_of_ne hpr with hlt | hlt
      · exact h1 p r q a b _ hpP hrP hqP hp5 hlt hq5 (Ne.symm hpq) (Ne.symm hrq) (by omega)
          (by omega) hq32 (by linear_combination hd)
      · exact h1 r p q b a _ hrP hpP hqP hr5 hlt hq5 (Ne.symm hrq) (Ne.symm hpq) (by omega)
          (by omega) hq32 (by linear_combination hd)

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
