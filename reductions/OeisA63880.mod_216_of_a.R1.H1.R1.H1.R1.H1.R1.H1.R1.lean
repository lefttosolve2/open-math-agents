import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step
-- OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H1.R1.H1
-- The step asks: no odd m with sigma m = 2 * usigma m has the tight form
--   m = q^3 * r^(even) * s^(8*b+3) * (primes of exponent 1 mod 4),
-- where the count of factors 2 has no slack left. That is open in general (it is as hard as the
-- odd case of the whole problem), so this file splits it by the number of primes of exponent
-- above 1, using the SIZE of sigma m / usigma m.
-- A prime of exponent 1 contributes the factor 1 to that quotient, and a prime power p^e
-- contributes  rho(p,e) = (p^(e+1) - 1) / ((p - 1) * (p^e + 1)),  which grows with e and stays
-- below p / (p - 1).
-- Proved here (copied from the reduction of the neighbouring step ...R1.H1.R1.H2.R1.H2.R1.H1,
-- where the two theorems were first proved):
--   (three_powers) for three different odd primes and exponents at least 2,
--         sigma(p1^e1) * sigma(p2^e2) * sigma(p3^e3) is never 2 * (p1^e1+1) * (p2^e2+1) * (p3^e3+1);
--   (three_only) an odd m with sigma m = 2 * usigma m cannot have exactly three primes of
--         exponent at least 2.
-- For the tight form this means that q, r, s are not enough: a fourth prime t of exponent
-- 1 mod 4 and at least 5 must divide m. What is left:
--   H1, exactly four primes of exponent above 1: m = q^3 * r^(even) * s^(8*b+3) * t^(4*c+5)
--       times a squarefree number. This one is a finite problem: the quotient is
--       rho(q,3) * rho(r,2a) * rho(s,8b+3) * rho(t,4c+5) with rho(q,3) = (q^2+1)/(q^2-q+1) known
--       exactly, the three smallest primes are 3, then 5 or 7, then at most 29, and for each
--       choice the fourth prime is bounded; a scratch count gives about 1400 size cases.
--   H2, at least five: two different further primes t, t' of exponents 1 mod 4, at least 5.
-- Credit: splitUnitary, unitarySum (reduction 1353), peel, the rho bounds, three_powers and
-- three_only are copied from the reductions named above, where most of them are private.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1_H1_R1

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


/-- The same, with the cofactor as a new number whose factorization forgets `q`. -/
private theorem peel2 {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (he : m.factorization q ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ n.factorization = m.factorization.erase q ∧
      σ 1 m = σ 1 (q^m.factorization q) * σ 1 n ∧
      usigma m = usigma n * (q^m.factorization q + 1) :=
  ⟨_, (Nat.ordCompl_pos q hm).ne', Nat.factorization_ordCompl m q, (peel hm hq he).1,
    (peel hm hq he).2⟩

/-- On a squarefree number every divisor is unitary. -/
private theorem usigma_squarefree {n : ℕ} (h : Squarefree n) : usigma n = σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply, usigma, unitaryDivisors, Finset.filter_true_of_mem]
  intro d hd
  apply Nat.coprime_of_squarefree_mul
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.1 hd).1]
  exact h

/-- `σ (p^e)` is `R p e` times `p^e + 1`, where `R p e` is the closed form of the quotient. -/
private theorem sig {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {p : ℕ} (hp : p.Prime) (e : ℕ) : ((σ 1 (p^e) : ℕ) : ℚ) = R p e * ((p:ℚ)^e + 1) := by
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (p:ℚ) - 1 ≠ 0 := by linarith
  have h3 : (p:ℚ)^e + 1 ≠ 0 := by positivity
  rw [hR, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  push_cast
  rw [geom_sum_eq (by linarith) (e+1), pow_succ]
  field_simp

private theorem R_pos {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < R p e := by
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hX : (1:ℚ) ≤ (p:ℚ)^e := one_le_pow₀ (by linarith)
  rw [hR]
  apply div_pos
  · nlinarith
  · apply mul_pos <;> linarith

/-- The quotient of a prime power of `p ≥ P` stays below `P / (P - 1)`. -/
private theorem R_le {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {P p : ℕ} (hP : 2 ≤ P) (h : P ≤ p) (e : ℕ) : R p e ≤ (P:ℚ) / ((P:ℚ) - 1) := by
  have h2 : (2:ℚ) ≤ P := by exact_mod_cast hP
  have hPp : (P:ℚ) ≤ p := by exact_mod_cast h
  have hX : (1:ℚ) ≤ (p:ℚ)^e := one_le_pow₀ (by linarith)
  rw [hR, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hPp) (by linarith : (0:ℚ) ≤ (p:ℚ)^e),
    mul_le_mul h2 (h2.trans hPp) (by norm_num) (by linarith)]

/-- The quotient grows with the exponent. -/
private theorem R_mono {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {p : ℕ} (hp : 2 ≤ p) (e0 e : ℕ) (h : e0 ≤ e) : R p e0 ≤ R p e := by
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hX0 : (1:ℚ) ≤ (p:ℚ)^e0 := one_le_pow₀ (by linarith)
  have hX : (p:ℚ)^e0 ≤ (p:ℚ)^e := pow_le_pow_right₀ (by linarith) h
  rw [hR, hR, div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℚ) ≤ (p:ℚ) - 1)
    (by linarith : (0:ℚ) ≤ (p:ℚ) + 1)) (sub_nonneg.2 hX)]

private theorem lt_two {a b c A B C : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) (h : A * B * C < 2) : a * b * c ≠ 2 := by
  have h1 : a * b ≤ A * B := mul_le_mul hA hB hb.le (ha.le.trans hA)
  have h2 : a * b * c ≤ A * B * C := mul_le_mul h1 hC hc.le ((mul_pos ha hb).le.trans h1)
  exact (h2.trans_lt h).ne

private theorem gt_two {a b c A B C : ℚ} (hA0 : 0 < A) (hB0 : 0 < B) (hC0 : 0 < C)
    (hA : A ≤ a) (hB : B ≤ b) (hC : C ≤ c) (h : 2 < A * B * C) : a * b * c ≠ 2 := by
  have h1 : A * B ≤ a * b := mul_le_mul hA hB hB0.le (hA0.le.trans hA)
  have h2 : A * B * C ≤ a * b * c := mul_le_mul h1 hC hC0.le ((mul_pos hA0 hB0).le.trans h1)
  exact (h.trans_le h2).ne'

/-- The primes 3, 5, 7. -/
private theorem c7 {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) : R 3 x * R 5 y * R 7 z ≠ 2 := by
  have p3 := R_pos hR (p := 3) (by norm_num)
  have p5 := R_pos hR (p := 5) (by norm_num)
  have p7 := R_pos hR (p := 7) (by norm_num)
  have u5 := R_le hR (P := 5) (by norm_num) le_rfl
  have u7 := R_le hR (P := 7) (by norm_num) le_rfl
  have m3 := R_mono hR (p := 3) (by norm_num)
  have m5 := R_mono hR (p := 5) (by norm_num)
  have m7 := R_mono hR (p := 7) (by norm_num)
  rcases (by omega : x = 2 ∨ x = 3 ∨ 4 ≤ x) with rfl | rfl | h4
  · exact lt_two (p3 _) (p5 _) (p7 _) le_rfl (u5 y) (u7 z) (by norm_num [hR])
  · rcases (by omega : y = 2 ∨ 3 ≤ y) with rfl | h3
    · exact lt_two (p3 _) (p5 _) (p7 _) le_rfl le_rfl (u7 z) (by norm_num [hR])
    · exact gt_two (p3 3) (p5 3) (p7 2) le_rfl (m5 3 y h3) (m7 2 z hz) (by norm_num [hR])
  · exact gt_two (p3 4) (p5 2) (p7 2) (m3 4 x h4) (m5 2 y hy) (m7 2 z hz) (by norm_num [hR])

/-- The primes 3, 5, 11. -/
private theorem c11 {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) : R 3 x * R 5 y * R 11 z ≠ 2 := by
  have p3 := R_pos hR (p := 3) (by norm_num)
  have p5 := R_pos hR (p := 5) (by norm_num)
  have p11 := R_pos hR (p := 11) (by norm_num)
  have u3 := R_le hR (P := 3) (by norm_num) le_rfl
  have u5 := R_le hR (P := 5) (by norm_num) le_rfl
  have u11 := R_le hR (P := 11) (by norm_num) le_rfl
  have m3 := R_mono hR (p := 3) (by norm_num)
  have m5 := R_mono hR (p := 5) (by norm_num)
  have m11 := R_mono hR (p := 11) (by norm_num)
  rcases (by omega : y = 2 ∨ 3 ≤ y) with rfl | h3
  · exact lt_two (p3 _) (p5 _) (p11 _) (u3 x) le_rfl (u11 z) (by norm_num [hR])
  rcases (by omega : x ≤ 3 ∨ x = 4 ∨ 5 ≤ x) with hx3 | rfl | h5
  · exact lt_two (p3 _) (p5 _) (p11 _) (m3 x 3 hx3) (u5 y) (u11 z) (by norm_num [hR])
  · rcases (by omega : y = 3 ∨ 4 ≤ y) with rfl | h4
    · rcases (by omega : z = 2 ∨ 3 ≤ z) with rfl | hz3
      · norm_num [hR]
      · exact gt_two (p3 4) (p5 3) (p11 3) le_rfl le_rfl (m11 3 z hz3) (by norm_num [hR])
    · exact gt_two (p3 4) (p5 4) (p11 2) le_rfl (m5 4 y h4) (m11 2 z hz) (by norm_num [hR])
  · exact gt_two (p3 5) (p5 3) (p11 2) (m3 5 x h5) (m5 3 y h3) (m11 2 z hz) (by norm_num [hR])

/-- The primes 3, 5, 13. -/
private theorem c13 {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) : R 3 x * R 5 y * R 13 z ≠ 2 := by
  have p3 := R_pos hR (p := 3) (by norm_num)
  have p5 := R_pos hR (p := 5) (by norm_num)
  have p13 := R_pos hR (p := 13) (by norm_num)
  have u3 := R_le hR (P := 3) (by norm_num) le_rfl
  have u5 := R_le hR (P := 5) (by norm_num) le_rfl
  have u13 := R_le hR (P := 13) (by norm_num) le_rfl
  have m3 := R_mono hR (p := 3) (by norm_num)
  have m5 := R_mono hR (p := 5) (by norm_num)
  have m13 := R_mono hR (p := 13) (by norm_num)
  rcases (by omega : y = 2 ∨ 3 ≤ y) with rfl | h3
  · exact lt_two (p3 _) (p5 _) (p13 _) (u3 x) le_rfl (u13 z) (by norm_num [hR])
  rcases (by omega : x ≤ 4 ∨ x = 5 ∨ 6 ≤ x) with hx4 | rfl | h6
  · exact lt_two (p3 _) (p5 _) (p13 _) (m3 x 4 hx4) (u5 y) (u13 z) (by norm_num [hR])
  · rcases (by omega : y = 3 ∨ 4 ≤ y) with rfl | h4
    · rcases (by omega : z = 2 ∨ z = 3 ∨ 4 ≤ z) with rfl | rfl | hz4
      · norm_num [hR]
      · norm_num [hR]
      · exact gt_two (p3 5) (p5 3) (p13 4) le_rfl le_rfl (m13 4 z hz4) (by norm_num [hR])
    · exact gt_two (p3 5) (p5 4) (p13 2) le_rfl (m5 4 y h4) (m13 2 z hz) (by norm_num [hR])
  · rcases (by omega : z = 2 ∨ 3 ≤ z) with rfl | hz3
    · rcases (by omega : y = 3 ∨ 4 ≤ y) with rfl | h4
      · exact lt_two (p3 _) (p5 _) (p13 _) (u3 x) le_rfl le_rfl (by norm_num [hR])
      · exact gt_two (p3 6) (p5 4) (p13 2) (m3 6 x h6) (m5 4 y h4) le_rfl (by norm_num [hR])
    · exact gt_two (p3 6) (p5 3) (p13 3) (m3 6 x h6) (m5 3 y h3) (m13 3 z hz3) (by norm_num [hR])

/-- Three odd primes in increasing order: the size bound leaves 3, 5 and one of 7, 11, 13. -/
private theorem sorted3 {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {p1 p2 p3 e1 e2 e3 : ℕ} (hp3 : p3.Prime) (o1 : p1 % 2 = 1) (o2 : p2 % 2 = 1)
    (o3 : p3 % 2 = 1) (g1 : 3 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2) (he3 : 2 ≤ e3) : R p1 e1 * R p2 e2 * R p3 e3 ≠ 2 := by
  have q1 := R_pos hR (p := p1) (by omega) e1
  have q2 := R_pos hR (p := p2) (by omega) e2
  have q3 := R_pos hR (p := p3) (by omega) e3
  by_cases a : 5 ≤ p1
  · exact lt_two q1 q2 q3 (R_le hR (P := 5) (by norm_num) a e1)
      (R_le hR (P := 7) (by norm_num) (by omega) e2)
      (R_le hR (P := 9) (by norm_num) (by omega) e3) (by norm_num)
  obtain rfl : p1 = 3 := by omega
  by_cases b : 7 ≤ p2
  · exact lt_two q1 q2 q3 (R_le hR (P := 3) (by norm_num) le_rfl e1)
      (R_le hR (P := 7) (by norm_num) b e2)
      (R_le hR (P := 9) (by norm_num) (by omega) e3) (by norm_num)
  obtain rfl : p2 = 5 := by omega
  by_cases c : 17 ≤ p3
  · exact lt_two q1 q2 q3 (R_le hR (P := 3) (by norm_num) le_rfl e1)
      (R_le hR (P := 5) (by norm_num) le_rfl e2)
      (R_le hR (P := 17) (by norm_num) c e3) (by norm_num)
  have h : p3 = 7 ∨ p3 = 9 ∨ p3 = 11 ∨ p3 = 13 ∨ p3 = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact c7 hR he1 he2 he3
  · exact absurd hp3 (by norm_num)
  · exact c11 hR he1 he2 he3
  · exact c13 hR he1 he2 he3
  · exact absurd hp3 (by norm_num)

/-- Three different odd primes in any order. -/
private theorem any3 {R : ℕ → ℕ → ℚ}
    (hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)))
    {p1 p2 p3 e1 e2 e3 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (o1 : p1 % 2 = 1) (o2 : p2 % 2 = 1) (o3 : p3 % 2 = 1)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2) (he3 : 2 ≤ e3) : R p1 e1 * R p2 e2 * R p3 e3 ≠ 2 := by
  have g1 : 3 ≤ p1 := by have := hp1.two_le; omega
  have g2 : 3 ≤ p2 := by have := hp2.two_le; omega
  have g3 : 3 ≤ p3 := by have := hp3.two_le; omega
  intro h
  rcases Nat.lt_or_gt_of_ne h12 with a | a <;> rcases Nat.lt_or_gt_of_ne h13 with b | b <;>
    rcases Nat.lt_or_gt_of_ne h23 with c | c
  · exact sorted3 hR hp3 o1 o2 o3 g1 a c he1 he2 he3 h
  · exact sorted3 hR hp2 o1 o3 o2 g1 b c he1 he3 he2 (by rw [← h]; ring)
  · omega
  · exact sorted3 hR hp2 o3 o1 o2 g3 b a he3 he1 he2 (by rw [← h]; ring)
  · exact sorted3 hR hp3 o2 o1 o3 g2 a b he2 he1 he3 (by rw [← h]; ring)
  · omega
  · exact sorted3 hR hp1 o2 o3 o1 g2 c b he2 he3 he1 (by rw [← h]; ring)
  · exact sorted3 hR hp1 o3 o2 o1 g3 c a he3 he2 he1 (by rw [← h]; ring)

/-- Three prime powers of different odd primes, with exponents at least 2, never give the
quotient `σ / usigma = 2`. -/
theorem three_powers {p1 p2 p3 e1 e2 e3 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (o1 : Odd p1) (o2 : Odd p2) (o3 : Odd p3) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (he1 : 2 ≤ e1) (he2 : 2 ≤ e2) (he3 : 2 ≤ e3) :
    σ 1 (p1^e1) * σ 1 (p2^e2) * σ 1 (p3^e3) ≠ 2 * ((p1^e1+1) * (p2^e2+1) * (p3^e3+1)) := by
  intro h
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ → ℚ, ∀ p e : ℕ,
      R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)) := ⟨_, fun _ _ => rfl⟩
  have h' : ((σ 1 (p1^e1) : ℕ) : ℚ) * ((σ 1 (p2^e2) : ℕ) : ℚ) * ((σ 1 (p3^e3) : ℕ) : ℚ)
      = 2 * ((((p1:ℚ)^e1+1) * ((p2:ℚ)^e2+1) * ((p3:ℚ)^e3+1))) := by exact_mod_cast h
  rw [sig hR hp1, sig hR hp2, sig hR hp3] at h'
  refine any3 hR hp1 hp2 hp3 (Nat.odd_iff.1 o1) (Nat.odd_iff.1 o2) (Nat.odd_iff.1 o3)
    h12 h13 h23 he1 he2 he3 ?_
  have hU : ((p1:ℚ)^e1+1) * ((p2:ℚ)^e2+1) * ((p3:ℚ)^e3+1) ≠ 0 := by positivity
  apply mul_right_cancel₀ hU
  linear_combination h'

/-- An odd `m` with `σ m = 2 * usigma m` cannot have exactly three primes of exponent at least 2:
the primes of exponent 1 do not change the quotient. -/
theorem three_only {m q s r : ℕ} (ho : Odd m) (hqs : q ≠ s) (hqr : q ≠ r) (hsr : s ≠ r)
    (hq : 2 ≤ m.factorization q) (hs : 2 ≤ m.factorization s) (hr : 2 ≤ m.factorization r)
    (hrest : ∀ p : ℕ, p ≠ q → p ≠ s → p ≠ r → m.factorization p ≤ 1) : ¬ A m := by
  intro hA
  have hm : m ≠ 0 := hA.1.ne'
  have pr : ∀ x : ℕ, 2 ≤ m.factorization x → x.Prime ∧ Odd x := by
    intro x hx
    have hp : x.Prime := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_prime m h] at hx
      omega
    exact ⟨hp, ho.of_dvd_nat (Nat.dvd_of_factorization_pos (by omega))⟩
  obtain ⟨pq, oq⟩ := pr q hq
  obtain ⟨ps, os⟩ := pr s hs
  obtain ⟨prr, orr⟩ := pr r hr
  obtain ⟨n1, hn1, f1, a1, b1⟩ := peel2 hm pq (by omega)
  have e1 : n1.factorization s = m.factorization s := by rw [f1, Finsupp.erase_ne hqs.symm]
  obtain ⟨n2, hn2, f2, a2, b2⟩ := peel2 hn1 ps (by omega)
  rw [e1] at a2 b2
  have e2 : n2.factorization r = m.factorization r := by
    rw [f2, Finsupp.erase_ne hsr.symm, f1, Finsupp.erase_ne hqr.symm]
  obtain ⟨n3, hn3, f3, a3, b3⟩ := peel2 hn2 prr (by omega)
  rw [e2] at a3 b3
  have sq : Squarefree n3 := by
    rw [Nat.squarefree_iff_factorization_le_one hn3]
    intro p
    rw [f3, f2, f1]
    by_cases h3 : p = r
    · subst h3
      rw [Finsupp.erase_same]
      exact Nat.zero_le _
    by_cases h2 : p = s
    · subst h2
      rw [Finsupp.erase_ne h3, Finsupp.erase_same]
      exact Nat.zero_le _
    by_cases h1 : p = q
    · subst h1
      rw [Finsupp.erase_ne h3, Finsupp.erase_ne h2, Finsupp.erase_same]
      exact Nat.zero_le _
    rw [Finsupp.erase_ne h3, Finsupp.erase_ne h2, Finsupp.erase_ne h1]
    exact hrest p h1 h2 h3
  have h := hA.2
  rw [a1, b1, a2, b2, a3, b3, usigma_squarefree sq] at h
  exact three_powers pq ps prr oq os orr hqs hqr hsr hq hs hr
    (Nat.eq_of_mul_eq_mul_right (ArithmeticFunction.sigma_pos 1 n3 hn3) (by linear_combination h))

/-- Exactly four primes of exponent above 1: the tight form with one more prime `t`, of exponent
`1 mod 4` and at least 5, and all remaining primes of exponent 1. -/
def H1 : Prop := ∀ m q r s t : ℕ, Odd m → m.factorization q = 3 → r.Prime → r ∣ m →
  Even (m.factorization r) → s ≠ q → m.factorization s % 8 = 3 →
  m.factorization t % 4 = 1 → 5 ≤ m.factorization t →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → p ≠ s → p ≠ t → m.factorization p = 1) → ¬ A m

/-- At least five primes of exponent above 1: the tight form with two different further primes
`t` and `t'`, both of exponent `1 mod 4` and at least 5. -/
def H2 : Prop := ∀ m q r s t t' : ℕ, Odd m → m.factorization q = 3 → r.Prime → r ∣ m →
  Even (m.factorization r) → s ≠ q → m.factorization s % 8 = 3 →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → p ≠ s → m.factorization p % 4 = 1) →
  m.factorization t % 4 = 1 → 5 ≤ m.factorization t →
  m.factorization t' % 4 = 1 → 5 ≤ m.factorization t' → t' ≠ t → ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro four five m q r s ho hq hr hrm her hsq hs hrest hA
  have hm : m ≠ 0 := hA.1.ne'
  have her2 : 2 ≤ m.factorization r := by
    have := hr.factorization_pos_of_dvd hm hrm
    obtain ⟨c, hc⟩ := her
    omega
  have hqr : q ≠ r := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  have hsr : s ≠ r := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  have hmod : ∀ x : ℕ, x ≠ q → x ≠ r → x ≠ s →
      m.factorization x = 0 ∨ m.factorization x % 4 = 1 := by
    intro x h1 h2 h3
    by_cases h0 : m.factorization x = 0
    · exact Or.inl h0
    · have hx : x.Prime := by
        by_contra h
        exact h0 (Nat.factorization_eq_zero_of_not_prime m h)
      exact Or.inr (hrest x hx (Nat.dvd_of_factorization_pos h0) h1 h2 h3)
  by_cases h4 : ∃ t : ℕ, t ≠ q ∧ t ≠ r ∧ t ≠ s ∧ 2 ≤ m.factorization t
  · obtain ⟨t, h1, h2, h3, ht⟩ := h4
    have ht4 : m.factorization t % 4 = 1 ∧ 5 ≤ m.factorization t := by
      rcases hmod t h1 h2 h3 with h | h <;> omega
    by_cases h5 : ∃ t' : ℕ, t' ≠ q ∧ t' ≠ r ∧ t' ≠ s ∧ t' ≠ t ∧ 2 ≤ m.factorization t'
    · obtain ⟨t', h1', h2', h3', hne, ht'⟩ := h5
      have ht4' : m.factorization t' % 4 = 1 ∧ 5 ≤ m.factorization t' := by
        rcases hmod t' h1' h2' h3' with h | h <;> omega
      exact five m q r s t t' ho hq hr hrm her hsq hs hrest ht4.1 ht4.2 ht4'.1 ht4'.2 hne hA
    · refine four m q r s t ho hq hr hrm her hsq hs ht4.1 ht4.2
        (fun x hx hxm hxq hxr hxs hxt => ?_) hA
      have h1x := hrest x hx hxm hxq hxr hxs
      by_contra hne1
      exact h5 ⟨x, hxq, hxr, hxs, hxt, by omega⟩
  · refine three_only ho hsq.symm hqr hsr (by omega) (by omega) her2 (fun x h1 h2 h3 => ?_) hA
    by_contra hgt
    exact h4 ⟨x, h1, h3, h2, by omega⟩

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1_H1_R1
