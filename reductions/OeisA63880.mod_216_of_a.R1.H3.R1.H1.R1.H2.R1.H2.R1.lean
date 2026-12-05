import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1 of step
-- OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2
-- Credit: @Jakeybakeypants
-- Exact 2-adic count. Write v for the 2-adic valuation and, for a prime power p^n dividing
-- the odd number t exactly, d(n) = v (sigma (p^n)) - v (p^n + 1). Then d(n) = -1 exactly
-- for n even and nonzero, d(n) = 0 for n = 1 mod 4, d(n) = 1 for n = 3 mod 8, d(n) = 2
-- for n = 7 mod 16 and d(n) is at least 3 for n = 15 mod 16. The equation
-- 7 * sigma t = 10 * usigma t forces the d(n) to add up to exactly 1. With an exponent
-- 7 mod 8 and a nonzero even exponent present this leaves three shapes: exactly one even
-- exponent (then the big exponent is 7 mod 16 and every other exponent is 1 mod 4), or
-- two even exponents with the big exponent 7 mod 16 and a further exponent 3 mod 4, or
-- two even exponents with the big exponent 15 mod 16. Everything else is refuted here.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1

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
  rw [padicValNat.mul (p := 2) ha (by omega), v_odd h, add_zero]

private theorem v_sq {x : ℕ} (hx : x % 2 = 1) {G : ℕ} (hG : G ≠ 0) :
    padicValNat 2 ((x*x+1) * G) = 1 + padicValNat 2 G := by
  obtain ⟨c, hc⟩ : ∃ c, x*x+1 = 2*(2*c+1) := by
    obtain ⟨d, rfl⟩ : ∃ d, x = 2*d+1 := ⟨x/2, by omega⟩
    exact ⟨d*d+d, by ring⟩
  rw [hc, padicValNat.mul (p := 2) (by omega : 2*(2*c+1) ≠ 0) hG,
    padicValNat.mul (p := 2) (a := 2) (b := 2*c+1) (by omega) (by omega),
    padicValNat_self (p := 2), v_odd (n := 2*c+1) (by omega), add_zero]

private theorem pp_val {p : ℕ} (hp : p % 2 = 1) {n : ℕ} (hn : n ≠ 0) :
    (n % 2 = 0 →
      padicValNat 2 (p^n+1) = padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) + 1) ∧
    (n % 4 = 1 →
      padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) = padicValNat 2 (p^n+1)) ∧
    (n % 8 = 3 →
      padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) = padicValNat 2 (p^n+1) + 1) ∧
    (n % 16 = 7 →
      padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k) = padicValNat 2 (p^n+1) + 2) ∧
    (n % 16 = 15 →
      padicValNat 2 (p^n+1) + 3 ≤ padicValNat 2 (∑ k ∈ Finset.range (n+1), p^k)) := by
  have hodd : Odd p := Nat.odd_iff.2 hp
  have hpp : Odd (p*p) := hodd.mul hodd
  have hp4 : Odd (p*p*(p*p)) := hpp.mul hpp
  have hp8 : Odd (p*p*(p*p)*(p*p*(p*p))) := hp4.mul hp4
  have hpp2 : (p*p) % 2 = 1 := Nat.odd_iff.1 hpp
  have hp0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have hpp0 : p*p + 1 ≠ 0 := Nat.succ_ne_zero (p*p)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j*2 := ⟨n/2, by omega⟩
    have hs : (∑ k ∈ Finset.range (j*2+1), p^k) % 2 = 1 := by
      have := geom_mod2 hodd (j*2+1)
      omega
    obtain ⟨d, hd⟩ : ∃ d, p^j = 2*d+1 :=
      ⟨p^j/2, by have := Nat.odd_iff.1 (hodd.pow (n := j)); omega⟩
    have he : p^(j*2) + 1 = 2*(2*(d*d+d)+1) := by
      rw [pow_mul, hd]
      ring
    have e1 := v_odd hs
    have e2 := padicValNat.mul (p := 2) (a := 2) (b := 2*(d*d+d)+1) (by omega) (by omega)
    have e3 := padicValNat_self (p := 2)
    have e4 := v_odd (n := 2*(d*d+d)+1) (by omega)
    rw [he]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*(2*m)+1 := ⟨n/4, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp (2*m)
    have hG : (∑ i ∈ Finset.range (2*m+1), (p*p)^i) % 2 = 1 := by
      have := geom_mod2 hpp (2*m+1)
      omega
    rw [hu, v_mul_odd hp0 hO, show 2*(2*m)+1+1 = 2*(2*m+1) by omega, geom2,
      v_mul_odd hp0 hG]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*(2*(2*m)+1)+1 := ⟨n/8, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp (2*(2*m)+1)
    have hG : (∑ i ∈ Finset.range (2*m+1), (p*p*(p*p))^i) % 2 = 1 := by
      have := geom_mod2 hp4 (2*m+1)
      omega
    have hG0 : ∑ i ∈ Finset.range (2*m+1), (p*p*(p*p))^i ≠ 0 :=
      geom_ne _ (Nat.succ_ne_zero _)
    have e1 := padicValNat.mul (p := 2) hp0 (mul_ne_zero hpp0 hG0)
    have e2 := v_sq hp hG0
    have e3 := v_odd hG
    rw [hu, v_mul_odd hp0 hO, show 2*(2*(2*m)+1)+1+1 = 2*(2*(2*m+1)) by omega, geom2,
      geom2]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*(2*(2*(2*m)+1)+1)+1 := ⟨n/16, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp (2*(2*(2*m)+1)+1)
    have hG : (∑ i ∈ Finset.range (2*m+1), (p*p*(p*p)*(p*p*(p*p)))^i) % 2 = 1 := by
      have := geom_mod2 hp8 (2*m+1)
      omega
    have hG0 : ∑ i ∈ Finset.range (2*m+1), (p*p*(p*p)*(p*p*(p*p)))^i ≠ 0 :=
      geom_ne _ (Nat.succ_ne_zero _)
    have hG1 : (p*p*(p*p)+1) * ∑ i ∈ Finset.range (2*m+1), (p*p*(p*p)*(p*p*(p*p)))^i ≠ 0 :=
      mul_ne_zero (Nat.succ_ne_zero _) hG0
    have e1 := padicValNat.mul (p := 2) hp0 (mul_ne_zero hpp0 hG1)
    have e2 := v_sq hp hG1
    have e3 := v_sq hpp2 hG0
    have e4 := v_odd hG
    rw [hu, v_mul_odd hp0 hO,
      show 2*(2*(2*(2*m)+1)+1)+1+1 = 2*(2*(2*(2*m+1))) by omega, geom2, geom2, geom2]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*(2*(2*(2*m+1)+1)+1)+1 := ⟨n/16, by omega⟩
    obtain ⟨O, hO, hu⟩ := oddpow hp (2*(2*(2*m+1)+1)+1)
    have hG : (∑ i ∈ Finset.range (2*(m+1)), (p*p*(p*p)*(p*p*(p*p)))^i) % 2 = 0 := by
      have := geom_mod2 hp8 (2*(m+1))
      omega
    have hG0 : ∑ i ∈ Finset.range (2*(m+1)), (p*p*(p*p)*(p*p*(p*p)))^i ≠ 0 :=
      geom_ne _ (by omega)
    have hG1 : (p*p*(p*p)+1) * ∑ i ∈ Finset.range (2*(m+1)), (p*p*(p*p)*(p*p*(p*p)))^i ≠ 0 :=
      mul_ne_zero (Nat.succ_ne_zero _) hG0
    have e0 := one_le_padicValNat_of_dvd (p := 2) hG0 (by omega)
    have e1 := padicValNat.mul (p := 2) hp0 (mul_ne_zero hpp0 hG1)
    have e2 := v_sq hp hG1
    have e3 := v_sq hpp2 hG0
    rw [hu, v_mul_odd hp0 hO,
      show 2*(2*(2*(2*m+1)+1)+1)+1+1 = 2*(2*(2*(2*(m+1)))) by omega, geom2, geom2, geom2]
    omega

private theorem peel {t q : ℕ} (ho : Odd t) (hn : t.factorization q ≠ 0) :
    ∃ u a b : ℕ, Odd u ∧ u < t ∧ u.factorization q = 0 ∧
      (∀ r, r ≠ q → u.factorization r = t.factorization r) ∧
      padicValNat 2 (σ 1 t) = a + padicValNat 2 (σ 1 u) ∧
      padicValNat 2 (usigma t) = b + padicValNat 2 (usigma u) ∧
      (t.factorization q % 2 = 0 → b = a + 1) ∧
      (t.factorization q % 4 = 1 → a = b) ∧
      (t.factorization q % 8 = 3 → a = b + 1) ∧
      (t.factorization q % 16 = 7 → a = b + 2) ∧
      (t.factorization q % 16 = 15 → b + 3 ≤ a) := by
  have hq : q.Prime := by
    by_contra h
    exact hn (Nat.factorization_eq_zero_of_not_prime t h)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ho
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
  obtain ⟨l0, l1, l3, l7, l15⟩ := pp_val hqo hn
  have hlt : u < t :=
    calc u < q ^ t.factorization q * u :=
          lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu0) h1
      _ = t := htu
  exact ⟨u, _, _, huo, hlt, Nat.factorization_eq_zero_of_not_dvd hqu,
    fun r hr => by rw [hfac, Finsupp.erase_ne hr], hv, hvu, l0, l1, l3, l7, l15⟩

private theorem balance (t : ℕ) : Odd t →
    ((∀ q, t.factorization q % 4 ≠ 3) →
      padicValNat 2 (σ 1 t) ≤ padicValNat 2 (usigma t)) ∧
    ((∀ q, t.factorization q % 2 = 0 → t.factorization q = 0) →
      padicValNat 2 (usigma t) ≤ padicValNat 2 (σ 1 t)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ho
    by_cases h1 : t = 1
    · subst h1
      have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
      have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
      rw [e1, e2]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd h1
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp at ho
      have hn : t.factorization q ≠ 0 := (hq.factorization_pos_of_dvd ht0 hqt).ne'
      obtain ⟨u, a, b, huo, hlt, huq, hur, hs, hus, c0, c1, c3, c7, c15⟩ := peel ho hn
      obtain ⟨g1, g2⟩ := ih u hlt huo
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hu : ∀ r, u.factorization r % 4 ≠ 3 := by
          intro r
          by_cases hr : r = q
          · rw [hr, huq]
            omega
          · rw [hur r hr]
            exact h r
        have k1 := g1 hu
        have k2 := h q
        omega
      · have hu : ∀ r, u.factorization r % 2 = 0 → u.factorization r = 0 := by
          intro r hx
          by_cases hr : r = q
          · rw [hr]
            exact huq
          · rw [hur r hr] at hx ⊢
            exact h r hx
        have k1 := g2 hu
        have k2 := h q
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

def H1 : Prop := ∀ t p q : ℕ, Odd t → ¬ 3 ∣ t → t.factorization p ≠ 0 →
  Even (t.factorization p) → t.factorization q % 16 = 7 →
  (∀ r, r ≠ p → r ≠ q → t.factorization r = 0 ∨ t.factorization r % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

def H2 : Prop := ∀ t p r q s : ℕ, Odd t → ¬ 3 ∣ t → p ≠ r → t.factorization p ≠ 0 →
  Even (t.factorization p) → t.factorization r ≠ 0 → Even (t.factorization r) →
  t.factorization q % 16 = 7 → s ≠ q → t.factorization s % 4 = 3 →
  7 * σ 1 t ≠ 10 * usigma t

def H3 : Prop := ∀ t p r q : ℕ, Odd t → ¬ 3 ∣ t → p ≠ r → t.factorization p ≠ 0 →
  Even (t.factorization p) → t.factorization r ≠ 0 → Even (t.factorization r) →
  t.factorization q % 16 = 15 → 7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → H3 → OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 t p q ho h3t hp0 hpe hq7 heq
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ho
  have hD := key ht0 heq
  have hpe2 : t.factorization p % 2 = 0 := Nat.even_iff.1 hpe
  have hpq : p ≠ q := by
    intro hpq
    rw [hpq] at hpe2
    omega
  obtain ⟨u, a, b, huo, -, huq, hur, hs, hus, -, -, -, c7, c15⟩ :=
    peel ho (q := q) (by omega)
  have hup : u.factorization p = t.factorization p := hur p hpq
  obtain ⟨w, a1, b1, hwo, -, hwp, hwx, hs1, hus1, c01, -, -, -, -⟩ :=
    peel huo (q := p) (by rw [hup]; exact hp0)
  have k0 := c01 (by rw [hup]; exact hpe2)
  have hwq : w.factorization q = 0 := by
    rw [hwx q (Ne.symm hpq)]
    exact huq
  have hwt : ∀ x, x ≠ p → x ≠ q → w.factorization x = t.factorization x := by
    intro x hxp hxq
    rw [hwx x hxp, hur x hxq]
  by_cases hE : ∃ r, r ≠ p ∧ t.factorization r ≠ 0 ∧ t.factorization r % 2 = 0
  · obtain ⟨r, hrp, hr0, hre⟩ := hE
    have hrq : r ≠ q := by
      intro hrq
      rw [hrq] at hre
      omega
    by_cases h15 : t.factorization q % 16 = 15
    · exact h3 t p r q ho h3t (Ne.symm hrp) hp0 hpe hr0 (Nat.even_iff.2 hre) h15 heq
    · have h7 : t.factorization q % 16 = 7 := by omega
      by_cases hS : ∃ s, s ≠ q ∧ t.factorization s % 4 = 3
      · obtain ⟨s, hsq, hs3⟩ := hS
        exact h2 t p r q s ho h3t (Ne.symm hrp) hp0 hpe hr0 (Nat.even_iff.2 hre) h7 hsq hs3
          heq
      · have hwr : w.factorization r = t.factorization r := hwt r hrp hrq
        obtain ⟨x, a2, b2, hxo, -, hxr, hxx, hs2, hus2, c02, -, -, -, -⟩ :=
          peel hwo (q := r) (by rw [hwr]; exact hr0)
        have k2 := c02 (by rw [hwr]; exact hre)
        have hx : ∀ y, x.factorization y % 4 ≠ 3 := by
          intro y
          by_cases hyr : y = r
          · rw [hyr, hxr]
            omega
          · rw [hxx y hyr]
            by_cases hyp : y = p
            · rw [hyp, hwp]
              omega
            · by_cases hyq : y = q
              · rw [hyq, hwq]
                omega
              · rw [hwt y hyp hyq]
                intro h4
                exact hS ⟨y, hyq, h4⟩
        have k1 := (balance x hxo).1 hx
        have k7 := c7 h7
        omega
  · have hall : ∀ x, x ≠ p → t.factorization x % 2 = 0 → t.factorization x = 0 := by
      intro x hxp hx
      by_contra h0
      exact hE ⟨x, hxp, h0, hx⟩
    have hw : ∀ x, w.factorization x % 2 = 0 → w.factorization x = 0 := by
      intro x hx
      by_cases hxp : x = p
      · rw [hxp]
        exact hwp
      · by_cases hxq : x = q
        · rw [hxq]
          exact hwq
        · rw [hwt x hxp hxq] at hx ⊢
          exact hall x hxp hx
    have k1 := (balance w hwo).2 hw
    have h7 : t.factorization q % 16 = 7 := by
      by_contra h
      have k15 := c15 (by omega)
      omega
    have k7 := c7 h7
    refine h1 t p q ho h3t hp0 hpe h7 (fun x hxp hxq => ?_) heq
    by_contra hcon
    have hxe := hall x hxp
    have hwxx : w.factorization x = t.factorization x := hwt x hxp hxq
    obtain ⟨y, a3, b3, hyo, -, hyx, hyy, hs3, hus3, -, -, c33, c37, c315⟩ :=
      peel hwo (q := x) (by rw [hwxx]; omega)
    have hy : ∀ z, y.factorization z % 2 = 0 → y.factorization z = 0 := by
      intro z hz
      by_cases hzx : z = x
      · rw [hzx]
        exact hyx
      · rw [hyy z hzx] at hz ⊢
        exact hw z hz
    have k3 := (balance y hyo).2 hy
    rw [hwxx] at c33 c37 c315
    omega

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1
