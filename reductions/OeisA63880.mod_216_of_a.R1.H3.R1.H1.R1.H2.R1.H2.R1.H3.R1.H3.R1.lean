import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1 of step
-- OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @Jakeybakeypants
-- The exact 2-adic count on the powerful t: for a prime power x^n dividing t exactly put
-- c(n) = v2 (sigma (x^n)) - v2 (x^n + 1); then c(n) = -1 for n even, c(n) = v2 ((n+1)/2)
-- for n odd, and 7 * sigma t = 10 * usigma t forces the c(n) to add up to exactly 1.
-- With three even exponents (at p, r, s) and an exponent 15 mod 16 (at q) this leaves:
-- a fourth even exponent (H4); or exactly three even exponents and then either
-- the big exponent is 31 mod 64 and every further exponent is 1 mod 4, or the big exponent
-- is 15 mod 32, exactly one further prime u has exponent 3 mod 8 and all the others have
-- exponent 1 mod 4 (H3). The first shape splits into t having a fifth prime (H2) or
-- being exactly p^(2a) r^(2b) s^(2c) q^n, which is stated explicitly as H1.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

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

private theorem v_lt {j c k : ℕ} (hk : k = 2^c) (hj : j ≠ 0) (h : j % k ≠ 0) :
    padicValNat 2 j < c := by
  subst hk
  by_contra hcon
  exact h (Nat.mod_eq_zero_of_dvd ((padicValNat_dvd_iff_le (p := 2) hj).2 (by omega)))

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
      (t.factorization q % 4 = 1 → a = b) ∧
      (t.factorization q % 4 = 3 → b + 1 ≤ a) ∧
      (t.factorization q % 8 = 7 → b + 2 ≤ a) ∧
      (t.factorization q % 32 = 15 → a = b + 3) ∧
      (t.factorization q % 32 = 31 → b + 4 ≤ a) ∧
      (t.factorization q % 64 = 63 → b + 5 ≤ a) := by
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
    fun r hr => by rw [hfac, Finsupp.erase_ne hr], hs, hus, hv, hvu, l0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have e := l1 h
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_lt (c := 1) (k := 2) (by norm_num) hj (by omega)
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 1) (k := 2) (by norm_num) hj (by omega)
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 2) (k := 4) (by norm_num) hj (by omega)
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 3) (k := 8) (by norm_num) hj (by omega)
    have g' := v_lt (c := 4) (k := 16) (by norm_num) hj (by omega)
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 4) (k := 16) (by norm_num) hj (by omega)
    omega
  · intro h
    have e := l1 (by omega)
    have g := v_ge (c := 5) (k := 32) (by norm_num) hj (by omega)
    omega

private theorem keep {t u q : ℕ} (huq : u.factorization q = 0)
    (hur : ∀ r, r ≠ q → u.factorization r = t.factorization r)
    (h : ∀ x, t.factorization x % 2 = 0 → t.factorization x = 0) :
    ∀ x, u.factorization x % 2 = 0 → u.factorization x = 0 := by
  intro x hx
  by_cases hr : x = q
  · rw [hr]
    exact huq
  · rw [hur x hr] at hx ⊢
    exact h x hx

private theorem balance (t : ℕ) : Odd t →
    (∀ q, t.factorization q % 2 = 0 → t.factorization q = 0) →
    padicValNat 2 (usigma t) ≤ padicValNat 2 (σ 1 t) ∧
    ((∀ q, t.factorization q % 4 ≠ 3) →
      padicValNat 2 (σ 1 t) = padicValNat 2 (usigma t)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ho h
    by_cases h1 : t = 1
    · subst h1
      have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
      have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
      have e : padicValNat 2 (usigma 1) = padicValNat 2 (σ 1 1) := by rw [e1, e2]
      exact ⟨e.le, fun _ => e.symm⟩
    · obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd h1
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact absurd ho (by decide)
      have hn : t.factorization q ≠ 0 := (hq.factorization_pos_of_dvd ht0 hqt).ne'
      obtain ⟨u, a, b, huo, hlt, -, huq, hur, -, -, hs, hus, -, c1, c41, -⟩ := peel ho hn
      obtain ⟨k1, k1'⟩ := ih u hlt huo (keep huq hur h)
      have k2 := h q
      refine ⟨?_, fun h4 => ?_⟩
      · have k3 := c1 (by omega)
        omega
      · have hu4 : ∀ r, u.factorization r % 4 ≠ 3 := by
          intro r
          by_cases hr : r = q
          · rw [hr, huq]
            decide
          · rw [hur r hr]
            exact h4 r
        have k5 := k1' hu4
        have k4 := h4 q
        have k6 := c41 (by omega)
        omega

private theorem gap1 {t z : ℕ} (ho : Odd t)
    (h : ∀ q, t.factorization q % 2 = 0 → t.factorization q = 0)
    (hz : t.factorization z % 4 = 3) :
    padicValNat 2 (usigma t) + 1 ≤ padicValNat 2 (σ 1 t) ∧
    (t.factorization z % 8 = 7 → padicValNat 2 (usigma t) + 2 ≤ padicValNat 2 (σ 1 t)) := by
  obtain ⟨u, a, b, huo, -, -, huq, hur, -, -, hs, hus, -, -, -, c43, c87, -⟩ :=
    peel ho (q := z) (by omega)
  obtain ⟨k1, -⟩ := balance u huo (keep huq hur h)
  have k3 := c43 hz
  refine ⟨by omega, fun h7 => ?_⟩
  have k7 := c87 h7
  omega

private theorem gap2 {t z w : ℕ} (ho : Odd t)
    (h : ∀ q, t.factorization q % 2 = 0 → t.factorization q = 0)
    (hz : t.factorization z % 4 = 3) (hwz : w ≠ z) (hw : t.factorization w % 4 = 3) :
    padicValNat 2 (usigma t) + 2 ≤ padicValNat 2 (σ 1 t) := by
  obtain ⟨u, a, b, huo, -, -, huq, hur, -, -, hs, hus, -, -, -, c43, -⟩ :=
    peel ho (q := z) (by omega)
  have huw : u.factorization w % 4 = 3 := by
    rw [hur w hwz]
    exact hw
  obtain ⟨k1, -⟩ := gap1 huo (keep huq hur h) huw
  have k3 := c43 hz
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

private theorem shape {d p r s q : ℕ} (ho : Odd d) (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hp0 : d.factorization p ≠ 0) (hpe : d.factorization p % 2 = 0)
    (hr0 : d.factorization r ≠ 0) (hre : d.factorization r % 2 = 0)
    (hs0 : d.factorization s ≠ 0) (hse : d.factorization s % 2 = 0)
    (hq : d.factorization q % 16 = 15)
    (hall : ∀ x, x ≠ p → x ≠ r → x ≠ s → d.factorization x % 2 = 0 → d.factorization x = 0)
    (heq : 7 * σ 1 d = 10 * usigma d) :
    (d.factorization q % 64 = 31 ∧ ∀ x, x ≠ p → x ≠ r → x ≠ s → x ≠ q →
      d.factorization x = 0 ∨ d.factorization x % 4 = 1) ∨
    (d.factorization q % 32 = 15 ∧ ∃ u, u ≠ p ∧ u ≠ r ∧ u ≠ s ∧ u ≠ q ∧
      d.factorization u % 8 = 3 ∧ ∀ x, x ≠ p → x ≠ r → x ≠ s → x ≠ q → x ≠ u →
        d.factorization x = 0 ∨ d.factorization x % 4 = 1) := by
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
  have hsq : s ≠ q := by
    intro h
    rw [h] at hse
    omega
  obtain ⟨u, a, b, huo, -, -, huq, hur, -, -, hv, hvu, -, -, -, -, -, c15, c31, c63⟩ :=
    peel ho (q := q) (by omega)
  have hup : u.factorization p = d.factorization p := hur p hpq
  obtain ⟨w, a1, b1, hwo, -, -, hwp, hwx, -, -, hv1, hvu1, c01, -⟩ :=
    peel huo (q := p) (by rw [hup]; exact hp0)
  have k0 := c01 (by rw [hup]; exact hpe)
  have hwr : w.factorization r = d.factorization r := by
    rw [hwx r (Ne.symm hpr), hur r hrq]
  obtain ⟨x, a2, b2, hxo, -, -, hxr, hxx, -, -, hv2, hvu2, c02, -⟩ :=
    peel hwo (q := r) (by rw [hwr]; exact hr0)
  have k2 := c02 (by rw [hwr]; exact hre)
  have hxs : x.factorization s = d.factorization s := by
    rw [hxx s (Ne.symm hrs), hwx s (Ne.symm hps), hur s hsq]
  obtain ⟨y, a3, b3, hyo, -, -, hys, hyy, -, -, hv3, hvu3, c03, -⟩ :=
    peel hxo (q := s) (by rw [hxs]; exact hs0)
  have k3 := c03 (by rw [hxs]; exact hse)
  have hyd : ∀ v, v ≠ p → v ≠ r → v ≠ s → v ≠ q → y.factorization v = d.factorization v := by
    intro v hvp hvr hvs hvq
    rw [hyy v hvs, hxx v hvr, hwx v hvp, hur v hvq]
  have hyp : y.factorization p = 0 := by
    rw [hyy p hps, hxx p hpr]
    exact hwp
  have hyr : y.factorization r = 0 := by
    rw [hyy r hrs]
    exact hxr
  have hyq : y.factorization q = 0 := by
    rw [hyy q (Ne.symm hsq), hxx q (Ne.symm hrq), hwx q (Ne.symm hpq)]
    exact huq
  have hye : ∀ v, y.factorization v % 2 = 0 → y.factorization v = 0 := by
    intro v hv
    by_cases hvp : v = p
    · rw [hvp]
      exact hyp
    · by_cases hvr : v = r
      · rw [hvr]
        exact hyr
      · by_cases hvs : v = s
        · rw [hvs]
          exact hys
        · by_cases hvq : v = q
          · rw [hvq]
            exact hyq
          · rw [hyd v hvp hvr hvs hvq] at hv ⊢
            exact hall v hvp hvr hvs hv
  obtain ⟨kb, kb1⟩ := balance y hyo hye
  have h34 : ∀ v, v ≠ p → v ≠ r → v ≠ s → v ≠ q →
      ¬ (d.factorization v = 0 ∨ d.factorization v % 4 = 1) → y.factorization v % 4 = 3 := by
    intro v hvp hvr hvs hvq hcon
    rw [hyd v hvp hvr hvs hvq]
    have k := hall v hvp hvr hvs
    omega
  rcases (by omega : d.factorization q % 32 = 31 ∨ d.factorization q % 32 = 15) with h31 | h15
  · left
    have k31 := c31 h31
    refine ⟨?_, fun v hvp hvr hvs hvq => ?_⟩
    · by_contra h
      have k63 := c63 (by omega)
      omega
    · by_contra hcon
      have g := (gap1 hyo hye (h34 v hvp hvr hvs hvq hcon)).1
      omega
  · right
    have k15 := c15 h15
    have hex : ∃ v, y.factorization v % 4 = 3 := by
      by_contra hne
      have k := kb1 (fun v hv => hne ⟨v, hv⟩)
      omega
    obtain ⟨v, hv4⟩ := hex
    have hvp : v ≠ p := by
      intro h
      rw [h, hyp] at hv4
      omega
    have hvr : v ≠ r := by
      intro h
      rw [h, hyr] at hv4
      omega
    have hvs : v ≠ s := by
      intro h
      rw [h, hys] at hv4
      omega
    have hvq : v ≠ q := by
      intro h
      rw [h, hyq] at hv4
      omega
    have hdv : d.factorization v = y.factorization v := (hyd v hvp hvr hvs hvq).symm
    obtain ⟨g1, g7⟩ := gap1 hyo hye hv4
    refine ⟨h15, v, hvp, hvr, hvs, hvq, ?_, fun z hzp hzr hzs hzq hzv => ?_⟩
    · rw [hdv]
      by_contra h8
      have k7 := g7 (by omega)
      omega
    · by_contra hcon
      have g := gap2 hyo hye hv4 hzv (h34 z hzp hzr hzs hzq hcon)
      omega

private theorem four {d p r s q : ℕ} (ho : Odd d) (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hpq : p ≠ q) (hrq : r ≠ q) (hsq : s ≠ q)
    (hp0 : d.factorization p ≠ 0) (hr0 : d.factorization r ≠ 0)
    (hs0 : d.factorization s ≠ 0) (hq0 : d.factorization q ≠ 0)
    (hall : ∀ x, x ≠ p → x ≠ r → x ≠ s → x ≠ q → d.factorization x = 0) :
    σ 1 d = σ 1 (q ^ d.factorization q) * (σ 1 (p ^ d.factorization p) *
      (σ 1 (r ^ d.factorization r) * σ 1 (s ^ d.factorization s))) ∧
    usigma d = (s ^ d.factorization s + 1) * (r ^ d.factorization r + 1) *
      (p ^ d.factorization p + 1) * (q ^ d.factorization q + 1) := by
  obtain ⟨u, a, b, huo, -, -, huq, hur, hs, hus, -⟩ := peel ho hq0
  have hup : u.factorization p = d.factorization p := hur p hpq
  obtain ⟨w, a1, b1, hwo, -, -, hwp, hwx, hs1, hus1, -⟩ :=
    peel huo (q := p) (by rw [hup]; exact hp0)
  have hwr : w.factorization r = d.factorization r := by
    rw [hwx r (Ne.symm hpr), hur r hrq]
  obtain ⟨x, a2, b2, hxo, -, -, hxr, hxx, hs2, hus2, -⟩ :=
    peel hwo (q := r) (by rw [hwr]; exact hr0)
  have hxs : x.factorization s = d.factorization s := by
    rw [hxx s (Ne.symm hrs), hwx s (Ne.symm hps), hur s hsq]
  obtain ⟨y, a3, b3, hyo, -, -, hys, hyy, hs3, hus3, -⟩ :=
    peel hxo (q := s) (by rw [hxs]; exact hs0)
  have hy1 : y = 1 := by
    by_contra h1
    obtain ⟨z, hz, hzy⟩ := Nat.exists_prime_and_dvd h1
    have hy0 : y ≠ 0 := by
      intro h
      rw [h] at hyo
      exact absurd hyo (by decide)
    have hpos := hz.factorization_pos_of_dvd hy0 hzy
    by_cases hzs : z = s
    · rw [hzs, hys] at hpos
      exact lt_irrefl 0 hpos
    · rw [hyy z hzs] at hpos
      by_cases hzr : z = r
      · rw [hzr, hxr] at hpos
        exact lt_irrefl 0 hpos
      · rw [hxx z hzr] at hpos
        by_cases hzp : z = p
        · rw [hzp, hwp] at hpos
          exact lt_irrefl 0 hpos
        · rw [hwx z hzp] at hpos
          by_cases hzq : z = q
          · rw [hzq, huq] at hpos
            exact lt_irrefl 0 hpos
          · rw [hur z hzq, hall z hzp hzr hzs hzq] at hpos
            exact lt_irrefl 0 hpos
  rw [hy1] at hs3 hus3
  have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
  have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
  rw [e1, mul_one, hxs] at hs3
  rw [e2, one_mul, hxs] at hus3
  rw [hwr] at hs2 hus2
  rw [hup] at hs1 hus1
  constructor
  · rw [hs, hs1, hs2, hs3]
  · rw [hus, hus1, hus2, hus3]

def H1 : Prop := ∀ p r s q a b c n : ℕ, p.Prime → r.Prime → s.Prime → q.Prime → 5 ≤ p →
  p < r → r < s → 5 ≤ q → q ≠ p → q ≠ r → q ≠ s → a ≠ 0 → b ≠ 0 → c ≠ 0 → n % 64 = 31 →
  7 * (σ 1 (p^(2*a)) * σ 1 (r^(2*b)) * σ 1 (s^(2*c)) * σ 1 (q^n)) ≠
    10 * ((p^(2*a)+1) * (r^(2*b)+1) * (s^(2*c)+1) * (q^n+1))

def H2 : Prop := ∀ t p r s q u : ℕ, Odd t → ¬ 3 ∣ t → (∀ x, t.factorization x ≠ 1) → p ≠ r →
  p ≠ s → r ≠ s → t.factorization p ≠ 0 → Even (t.factorization p) →
  t.factorization r ≠ 0 → Even (t.factorization r) → t.factorization s ≠ 0 →
  Even (t.factorization s) → t.factorization q % 64 = 31 → u ≠ p → u ≠ r → u ≠ s → u ≠ q →
  t.factorization u ≠ 0 →
  (∀ x, x ≠ p → x ≠ r → x ≠ s → x ≠ q → t.factorization x = 0 ∨ t.factorization x % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

def H3 : Prop := ∀ t p r s q u : ℕ, Odd t → ¬ 3 ∣ t → (∀ x, t.factorization x ≠ 1) → p ≠ r →
  p ≠ s → r ≠ s → t.factorization p ≠ 0 → Even (t.factorization p) →
  t.factorization r ≠ 0 → Even (t.factorization r) → t.factorization s ≠ 0 →
  Even (t.factorization s) → t.factorization q % 32 = 15 → u ≠ p → u ≠ r → u ≠ s → u ≠ q →
  t.factorization u % 8 = 3 →
  (∀ x, x ≠ p → x ≠ r → x ≠ s → x ≠ q → x ≠ u →
    t.factorization x = 0 ∨ t.factorization x % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

def H4 : Prop := ∀ t p r s u q : ℕ, Odd t → ¬ 3 ∣ t → (∀ x, t.factorization x ≠ 1) → p ≠ r →
  p ≠ s → p ≠ u → r ≠ s → r ≠ u → s ≠ u → t.factorization p ≠ 0 →
  Even (t.factorization p) → t.factorization r ≠ 0 → Even (t.factorization r) →
  t.factorization s ≠ 0 → Even (t.factorization s) → t.factorization u ≠ 0 →
  Even (t.factorization u) → t.factorization q % 16 = 15 → 7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 t p r s q ho h3t hpow hpr hps hrs hp0 hpe hr0 hre hs0 hse hq15 heq
  have hpe2 : t.factorization p % 2 = 0 := Nat.even_iff.1 hpe
  have hre2 : t.factorization r % 2 = 0 := Nat.even_iff.1 hre
  have hse2 : t.factorization s % 2 = 0 := Nat.even_iff.1 hse
  have hpq : p ≠ q := by
    intro h
    rw [h] at hpe2
    omega
  have hrq : r ≠ q := by
    intro h
    rw [h] at hre2
    omega
  have hsq : s ≠ q := by
    intro h
    rw [h] at hse2
    omega
  by_cases hE : ∃ u, u ≠ p ∧ u ≠ r ∧ u ≠ s ∧ t.factorization u ≠ 0 ∧
      t.factorization u % 2 = 0
  · obtain ⟨u, hup, hur, hus, hu0, hue⟩ := hE
    exact h4 t p r s u q ho h3t hpow hpr hps (Ne.symm hup) hrs (Ne.symm hur) (Ne.symm hus)
      hp0 hpe hr0 hre hs0 hse hu0 (Nat.even_iff.2 hue) hq15 heq
  have hall : ∀ x, x ≠ p → x ≠ r → x ≠ s → t.factorization x % 2 = 0 →
      t.factorization x = 0 := by
    intro x hxp hxr hxs hx
    by_contra h0
    exact hE ⟨x, hxp, hxr, hxs, h0, hx⟩
  rcases shape ho hpr hps hrs hp0 hpe2 hr0 hre2 hs0 hse2 hq15 hall heq with
    ⟨hq64, hsh⟩ | ⟨hq32, u, hup, hur, hus, huq, hu8, hsh⟩
  · by_cases hS : ∃ u, u ≠ p ∧ u ≠ r ∧ u ≠ s ∧ u ≠ q ∧ t.factorization u ≠ 0
    · obtain ⟨u, hup, hur, hus, huq, hu0⟩ := hS
      exact h2 t p r s q u ho h3t hpow hpr hps hrs hp0 hpe hr0 hre hs0 hse hq64
        hup hur hus huq hu0 hsh heq
    · have hno : ∀ x, x ≠ p → x ≠ r → x ≠ s → x ≠ q → t.factorization x = 0 := by
        intro x hxp hxr hxs hxq
        by_contra h0
        exact hS ⟨x, hxp, hxr, hxs, hxq, h0⟩
      obtain ⟨hsd, husd⟩ := four ho hpr hps hrs hpq hrq hsq hp0 hr0 hs0 (by omega) hno
      obtain ⟨hpP, hp5⟩ := five_le ho h3t hp0
      obtain ⟨hrP, hr5⟩ := five_le ho h3t hr0
      obtain ⟨hsP, hs5⟩ := five_le ho h3t hs0
      obtain ⟨hqP, hq5⟩ := five_le ho h3t (p := q) (by omega)
      obtain ⟨a, ha⟩ : ∃ a, t.factorization p = 2*a := ⟨t.factorization p / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, t.factorization r = 2*b := ⟨t.factorization r / 2, by omega⟩
      obtain ⟨c, hc⟩ : ∃ c, t.factorization s = 2*c := ⟨t.factorization s / 2, by omega⟩
      rw [hsd, husd, ha, hb, hc] at heq
      rw [ha] at hp0
      rw [hb] at hr0
      rw [hc] at hs0
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hc0 : c ≠ 0 := by omega
      rcases lt_or_gt_of_ne hpr with l1 | l1 <;> rcases lt_or_gt_of_ne hps with l2 | l2 <;>
        rcases lt_or_gt_of_ne hrs with l3 | l3
      · exact h1 p r s q a b c _ hpP hrP hsP hqP hp5 l1 l3 hq5 (Ne.symm hpq) (Ne.symm hrq)
          (Ne.symm hsq) ha0 hb0 hc0 hq64 (by linear_combination heq)
      · exact h1 p s r q a c b _ hpP hsP hrP hqP hp5 l2 l3 hq5 (Ne.symm hpq) (Ne.symm hsq)
          (Ne.symm hrq) ha0 hc0 hb0 hq64 (by linear_combination heq)
      · omega
      · exact h1 s p r q c a b _ hsP hpP hrP hqP hs5 l2 l1 hq5 (Ne.symm hsq) (Ne.symm hpq)
          (Ne.symm hrq) hc0 ha0 hb0 hq64 (by linear_combination heq)
      · exact h1 r p s q b a c _ hrP hpP hsP hqP hr5 l1 l2 hq5 (Ne.symm hrq) (Ne.symm hpq)
          (Ne.symm hsq) hb0 ha0 hc0 hq64 (by linear_combination heq)
      · omega
      · exact h1 r s p q b c a _ hrP hsP hpP hqP hr5 l3 l2 hq5 (Ne.symm hrq) (Ne.symm hsq)
          (Ne.symm hpq) hb0 hc0 ha0 hq64 (by linear_combination heq)
      · exact h1 s r p q c b a _ hsP hrP hpP hqP hs5 l3 l1 hq5 (Ne.symm hsq) (Ne.symm hrq)
          (Ne.symm hpq) hc0 hb0 ha0 hq64 (by linear_combination heq)
  · exact h3 t p r s q u ho h3t hpow hpr hps hrs hp0 hpe hr0 hre hs0 hse hq32
      hup hur hus huq hu8 hsh heq

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
