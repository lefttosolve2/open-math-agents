import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step
-- OeisA63880.mod_216_of_a.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @Jakeybakeypants
-- The step: t odd, 3 not dividing t, no exponent equal to one, t = p^(2a) r^(2b) q^n times
-- at least one further prime, n = 15 mod 32, every further exponent 1 mod 4; then
-- 7 * sigma t is not 10 * usigma t. Sizes alone do not close this (the number of further
-- primes is not bounded), so it is split by the number of further primes.
-- Exactly one further prime s: t = p^(2a) r^(2b) q^n s^e with e = 1 mod 4, e >= 5. The
-- product forms of sigma t and usigma t are proved here, and so is the fact that 7 divides
-- q^n+1 or s^e+1 (7 never divides x^(2a)+1, squares mod 7 being 0, 1, 2, 4). This four-prime
-- statement is of finite type: with rho(x,e) = sigma(x^e)/(x^e+1) < x/(x-1) the smallest
-- prime is 5 or 7. It is split by the place of 5: H1 no prime is 5 (then the primes are
-- 7, 11, 13 and one prime up to 37, or 7, 11, 17, 19), H2 q or s is 5, H3 p is 5.
-- H4 is the rest: at least two further primes s, u.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
    ∃ u : ℕ, Odd u ∧ u.factorization q = 0 ∧
      (∀ r, r ≠ q → u.factorization r = t.factorization r) ∧
      σ 1 t = σ 1 (q ^ t.factorization q) * σ 1 u ∧
      usigma t = usigma u * (q ^ t.factorization q + 1) := by
  have hq : q.Prime := by
    by_contra h
    exact hn (Nat.factorization_eq_zero_of_not_prime t h)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact absurd ho (by decide)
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
  have hs : σ 1 t = σ 1 (q ^ t.factorization q) * σ 1 u := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co, htu]
  have hus : usigma t = usigma u * (q ^ t.factorization q + 1) := by
    rw [← unitarySum (Nat.pos_of_ne_zero hu0) hpp co, mul_comm u, htu]
  exact ⟨u, huo, Nat.factorization_eq_zero_of_not_dvd hqu,
    fun r hr => by rw [hfac, Finsupp.erase_ne hr], hs, hus⟩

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

private theorem seven_le {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) (hne : x ≠ 5) : 7 ≤ x := by
  by_contra h
  have h6 : x = 6 := by omega
  rw [h6] at hx
  exact absurd hx (by norm_num)

private theorem sq7 (x a : ℕ) : ¬ 7 ∣ x^(2*a) + 1 := by
  intro h
  have e : x^(2*a) = x^a * x^a := by rw [two_mul, pow_add]
  rw [e] at h
  have h1 : (x^a * x^a) % 7 = ((x^a % 7) * (x^a % 7)) % 7 := Nat.mul_mod _ _ _
  have h2 : x^a % 7 < 7 := Nat.mod_lt _ (by norm_num)
  generalize x^a % 7 = y at h1 h2
  interval_cases y <;> omega

private theorem four {d p r q s : ℕ} (ho : Odd d) (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q)
    (hsp : s ≠ p) (hsr : s ≠ r) (hsq : s ≠ q)
    (hp0 : d.factorization p ≠ 0) (hr0 : d.factorization r ≠ 0)
    (hq0 : d.factorization q ≠ 0) (hs0 : d.factorization s ≠ 0)
    (hall : ∀ x, x ≠ p → x ≠ r → x ≠ q → x ≠ s → d.factorization x = 0) :
    σ 1 d = σ 1 (s ^ d.factorization s) * (σ 1 (q ^ d.factorization q) *
      (σ 1 (p ^ d.factorization p) * σ 1 (r ^ d.factorization r))) ∧
    usigma d = (r ^ d.factorization r + 1) * (p ^ d.factorization p + 1) *
      (q ^ d.factorization q + 1) * (s ^ d.factorization s + 1) := by
  obtain ⟨v, hvo, hvs, hvx, hs0', hus0⟩ := peel ho hs0
  have hvq : v.factorization q = d.factorization q := hvx q (Ne.symm hsq)
  obtain ⟨u, huo, huq, hur, hs, hus⟩ := peel hvo (q := q) (by rw [hvq]; exact hq0)
  have hup : u.factorization p = d.factorization p := by
    rw [hur p hpq, hvx p (Ne.symm hsp)]
  obtain ⟨w, hwo, hwp, hwx, hs1, hus1⟩ := peel huo (q := p) (by rw [hup]; exact hp0)
  have hwr : w.factorization r = d.factorization r := by
    rw [hwx r (Ne.symm hpr), hur r hrq, hvx r (Ne.symm hsr)]
  obtain ⟨x, hxo, hxr, hxx, hs2, hus2⟩ := peel hwo (q := r) (by rw [hwr]; exact hr0)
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
        · rw [hur y hyq] at hpos
          by_cases hys : y = s
          · rw [hys, hvs] at hpos
            exact lt_irrefl 0 hpos
          · rw [hvx y hys, hall y hyp hyr hyq hys] at hpos
            exact lt_irrefl 0 hpos
  rw [hx1] at hs2 hus2
  have e1 : σ 1 1 = 1 := ArithmeticFunction.isMultiplicative_sigma.map_one
  have e2 : usigma 1 = 1 := OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1.usigma_one
  rw [e1, mul_one, hwr] at hs2
  rw [e2, one_mul, hwr] at hus2
  rw [hup] at hs1 hus1
  rw [hvq] at hs hus
  constructor
  · rw [hs0', hs, hs1, hs2]
  · rw [hus0, hus, hus1, hus2]

def H1 : Prop := ∀ p r q s a b n e : ℕ, p.Prime → r.Prime → q.Prime → s.Prime → 7 ≤ p →
  p < r → 7 ≤ q → 7 ≤ s → q ≠ p → q ≠ r → s ≠ p → s ≠ r → s ≠ q → a ≠ 0 → b ≠ 0 →
  n % 32 = 15 → e % 4 = 1 → e ≠ 1 → (7 ∣ q^n+1 ∨ 7 ∣ s^e+1) →
  7 * (σ 1 (p^(2*a)) * σ 1 (r^(2*b)) * σ 1 (q^n) * σ 1 (s^e)) ≠
    10 * ((p^(2*a)+1) * (r^(2*b)+1) * (q^n+1) * (s^e+1))

def H2 : Prop := ∀ p r q s a b n e : ℕ, p.Prime → r.Prime → q.Prime → s.Prime → 7 ≤ p →
  p < r → 5 ≤ q → 5 ≤ s → (q = 5 ∨ s = 5) → q ≠ r → s ≠ r → s ≠ q → q ≠ p → s ≠ p →
  a ≠ 0 → b ≠ 0 → n % 32 = 15 → e % 4 = 1 → e ≠ 1 → (7 ∣ q^n+1 ∨ 7 ∣ s^e+1) →
  7 * (σ 1 (p^(2*a)) * σ 1 (r^(2*b)) * σ 1 (q^n) * σ 1 (s^e)) ≠
    10 * ((p^(2*a)+1) * (r^(2*b)+1) * (q^n+1) * (s^e+1))

def H3 : Prop := ∀ r q s a b n e : ℕ, r.Prime → q.Prime → s.Prime → 7 ≤ r → 7 ≤ q → 7 ≤ s →
  q ≠ r → s ≠ r → s ≠ q → a ≠ 0 → b ≠ 0 → n % 32 = 15 → e % 4 = 1 → e ≠ 1 →
  (7 ∣ q^n+1 ∨ 7 ∣ s^e+1) →
  7 * (σ 1 (5^(2*a)) * σ 1 (r^(2*b)) * σ 1 (q^n) * σ 1 (s^e)) ≠
    10 * ((5^(2*a)+1) * (r^(2*b)+1) * (q^n+1) * (s^e+1))

def H4 : Prop := ∀ t p r q s u : ℕ, Odd t → ¬ 3 ∣ t → (∀ x, t.factorization x ≠ 1) → p ≠ r →
  t.factorization p ≠ 0 → Even (t.factorization p) → t.factorization r ≠ 0 →
  Even (t.factorization r) → t.factorization q % 32 = 15 → s ≠ p → s ≠ r → s ≠ q →
  t.factorization s ≠ 0 → u ≠ p → u ≠ r → u ≠ q → u ≠ s → t.factorization u ≠ 0 →
  (∀ x, x ≠ p → x ≠ r → x ≠ q → t.factorization x = 0 ∨ t.factorization x % 4 = 1) →
  7 * σ 1 t ≠ 10 * usigma t

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 t p r q s ho h3t h1t hpr hp0 hpe hr0 hre hq32 hsp hsr hsq hs0 hsh heq
  have expl : ∀ p r q s a b n e : ℕ, p.Prime → r.Prime → q.Prime → s.Prime → 5 ≤ p →
      p < r → 5 ≤ q → 5 ≤ s → q ≠ p → q ≠ r → s ≠ p → s ≠ r → s ≠ q → a ≠ 0 → b ≠ 0 →
      n % 32 = 15 → e % 4 = 1 → e ≠ 1 →
      7 * (σ 1 (p^(2*a)) * σ 1 (r^(2*b)) * σ 1 (q^n) * σ 1 (s^e)) ≠
        10 * ((p^(2*a)+1) * (r^(2*b)+1) * (q^n+1) * (s^e+1)) := by
    intro p r q s a b n e hp hr hq hs hp5 hpr hq5 hs5 hqp hqr hsp hsr hsq ha hb hn he he1 heq
    have h7 : 7 ∣ q^n+1 ∨ 7 ∣ s^e+1 := by
      have p7 : Nat.Prime 7 := by norm_num
      have hd : 7 ∣ 10 * ((p^(2*a)+1) * (r^(2*b)+1) * (q^n+1) * (s^e+1)) := Dvd.intro _ heq
      rcases p7.dvd_mul.1 hd with h | h
      · omega
      · rcases p7.dvd_mul.1 h with h | h
        · rcases p7.dvd_mul.1 h with h | h
          · rcases p7.dvd_mul.1 h with h | h
            · exact absurd h (sq7 p a)
            · exact absurd h (sq7 r b)
          · exact Or.inl h
        · exact Or.inr h
    have hr7 : 7 ≤ r := seven_le hr (by omega) (by omega)
    by_cases hp5' : p = 5
    · subst hp5'
      exact h3 r q s a b n e hr hq hs hr7 (seven_le hq hq5 hqp) (seven_le hs hs5 hsp) hqr hsr
        hsq ha hb hn he he1 h7 heq
    · have hp7 : 7 ≤ p := seven_le hp hp5 hp5'
      by_cases h5 : q = 5 ∨ s = 5
      · exact h2 p r q s a b n e hp hr hq hs hp7 hpr hq5 hs5 h5 hqr hsr hsq hqp hsp ha hb hn he
          he1 h7 heq
      · exact h1 p r q s a b n e hp hr hq hs hp7 hpr (seven_le hq hq5 (fun h => h5 (Or.inl h)))
          (seven_le hs hs5 (fun h => h5 (Or.inr h))) hqp hqr hsp hsr hsq ha hb hn he he1 h7 heq
  by_cases hU : ∃ u, u ≠ p ∧ u ≠ r ∧ u ≠ q ∧ u ≠ s ∧ t.factorization u ≠ 0
  · obtain ⟨u, hup, hur, huq, hus, hu0⟩ := hU
    exact h4 t p r q s u ho h3t h1t hpr hp0 hpe hr0 hre hq32 hsp hsr hsq hs0 hup hur huq hus hu0
      hsh heq
  · have hall : ∀ x, x ≠ p → x ≠ r → x ≠ q → x ≠ s → t.factorization x = 0 := by
      intro x hxp hxr hxq hxs
      by_contra h0
      exact hU ⟨x, hxp, hxr, hxq, hxs, h0⟩
    have hpe2 : t.factorization p % 2 = 0 := Nat.even_iff.1 hpe
    have hre2 : t.factorization r % 2 = 0 := Nat.even_iff.1 hre
    have hpq : p ≠ q := by
      intro h
      rw [h] at hpe2
      omega
    have hrq : r ≠ q := by
      intro h
      rw [h] at hre2
      omega
    have hq0 : t.factorization q ≠ 0 := by omega
    obtain ⟨hsd, husd⟩ := four ho hpr hpq hrq hsp hsr hsq hp0 hr0 hq0 hs0 hall
    obtain ⟨hpP, hp5⟩ := five_le ho h3t hp0
    obtain ⟨hrP, hr5⟩ := five_le ho h3t hr0
    obtain ⟨hqP, hq5⟩ := five_le ho h3t hq0
    obtain ⟨hsP, hs5⟩ := five_le ho h3t hs0
    have hs4 : t.factorization s % 4 = 1 := by
      rcases hsh s hsp hsr hsq with h | h
      · exact absurd h hs0
      · exact h
    have hs1 := h1t s
    obtain ⟨a, ha⟩ : ∃ a, t.factorization p = 2*a := ⟨t.factorization p / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, t.factorization r = 2*b := ⟨t.factorization r / 2, by omega⟩
    rw [hsd, husd, ha, hb] at heq
    rw [ha] at hp0
    rw [hb] at hr0
    rcases lt_or_gt_of_ne hpr with hlt | hlt
    · exact expl p r q s a b _ _ hpP hrP hqP hsP hp5 hlt hq5 hs5 (Ne.symm hpq) (Ne.symm hrq)
        hsp hsr hsq (by omega) (by omega) hq32 hs4 hs1 (by linear_combination heq)
    · exact expl r p q s b a _ _ hrP hpP hqP hsP hr5 hlt hq5 hs5 (Ne.symm hrq) (Ne.symm hpq)
        hsr hsp hsq (by omega) (by omega) hq32 hs4 hs1 (by linear_combination heq)

end OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
