import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1

-- Reduction OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step
-- OeisA63880.mod_216_of_a.R1.H1.R1.H2.R1.H1.R1.H1
-- The step asks: no odd m with sigma m = 2 * usigma m has the Euler-like form
--   m = q^(16*i+7) * r^(even) * (primes with exponents 1 mod 4).
-- In this form the powers of 2 on both sides agree, so valuations at 2 say nothing more. Two new
-- pieces of information are proved here.
-- (1) mod_four_law, the ODD PARTS modulo 4. After removing all factors 2, both sides must agree
--     modulo 4. For an odd prime p of exponent e the odd parts of sigma (p^e) and of p^e + 1 differ
--     modulo 4 by a sign:
--       e = 1 mod 4: the sign of (e+1)/2, so -1 exactly when e = 5 mod 8, whatever p is;
--       e even: +1 if p = 3 mod 4, the sign of e+1 if p = 1 mod 4 (so -1 exactly when e = 2 mod 4);
--       e = 16*i+7: (-1)^i times the sign of p.
--     The product of all signs is +1. With N = i + [r = 1 mod 4 and its exponent is 2 mod 4]
--     + (number of primes of exponent 5 mod 8), this says: N is even if q = 1 mod 4 and odd if
--     q = 3 mod 4.
-- (2) third_prime, a size bound. Primes of exponent 1 contribute the factor 1 to
--     sigma m / usigma m, and sigma (p^e) / (p^e + 1) < p / (p - 1). Two odd primes give less than
--     (3/2) * (5/4) < 2, so a third prime s of exponent at least 2 exists; here its exponent is
--     4*k+5.
-- What is left: H1 (q = 1 mod 4, N even) and H2 (q = 3 mod 4, N odd), both with the prime s.
-- Credit: the unitary divisor decomposition is the one of reduction 1353; geom_split,
-- geom2, geom8, the induction scheme and the cofactor recursion come from the parent reductions.

namespace OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H1_R1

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

private theorem geom8 (p : ℕ) :
    ∑ i ∈ Finset.range 8, p^i = (p+1)*(p^2+1)*(p^4+1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- `(t+1)^n - 1 = t * (1 + (t+1) + ... + (t+1)^(n-1))`, without subtraction. -/
private theorem geom_pred (t n : ℕ) :
    (∑ k ∈ Finset.range n, (t+1)^k) * t + 1 = (t+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, ← ih]
    ring

/-- Even powers of an odd number are `1 mod 8`. -/
private theorem pow_even_mod (x n : ℕ) (hx : x % 2 = 1) : x^(2*n) % 8 = 1 := by
  have h2 : x^2 % 8 = 1 := by
    have h8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rw [Nat.pow_mod]
    rcases h8 with h | h | h | h <;> simp [h]
  rw [pow_mul, Nat.pow_mod, h2, one_pow]
  norm_num

/-- A sum of `n` numbers that are `1 mod 4` is `n mod 4`. -/
private theorem sum_one_mod (f : ℕ → ℕ) (n : ℕ) (hf : ∀ l, f l % 4 = 1) :
    (∑ l ∈ Finset.range n, f l) % 4 = n % 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := hf n
    omega

/-- Residues `1` and `3` modulo 4 multiply like signs: `1 + 2*s` stands for `(-1)^s`. -/
private theorem sign_mul {x y s t : ℕ} (hx : x % 4 = 1 + 2*(s%2)) (hy : y % 4 = 1 + 2*(t%2)) :
    (x*y) % 4 = 1 + 2*((s+t)%2) := by
  rw [Nat.mul_mod, hx, hy, Nat.add_mod s t 2]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one t with h' | h' <;> simp [h, h']

private theorem three_pow (c : ℕ) : 3^c % 4 = 1 + 2*(c%2) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [pow_succ]
    exact sign_mul ih (by norm_num)

/-- For odd `p = 2*a+1` and odd `e = 2*k+1`, the cofactor of `p+1` in `p^e+1` is `1 mod 4` when
`p = 1 mod 4`, and `e mod 4` when `p = 3 mod 4`. -/
private theorem odd_cofactor (a k : ℕ) :
    ∃ w : ℕ, (w % 4 = if a % 2 = 0 then 1 else (2*k+1) % 4) ∧
      (2*a+1)^(2*k+1)+1 = (2*a+1+1)*w := by
  induction k with
  | zero => exact ⟨1, by split_ifs <;> rfl, by ring⟩
  | succ k ih =>
    obtain ⟨w, hw, eqn⟩ := ih
    have hwpos : 0 < w := by split_ifs at hw <;> omega
    have hle : 2*a ≤ (2*a+1)^2*w :=
      le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ hwpos)
    have hW : (2*a+1)^2*w - 2*a + 2*a = (2*a+1)^2*w := Nat.sub_add_cancel hle
    refine ⟨(2*a+1)^2*w - 2*a, ?_, ?_⟩
    · have hsq : (2*a+1)^2*w = 4*((a^2+a)*w) + w := by ring
      rw [hsq] at hle ⊢
      split_ifs at hw ⊢ <;> omega
    · apply Nat.add_right_cancel (m := (2*a+1+1)*(2*a))
      rw [← mul_add, hW]
      have h2 : (2*a+1+1) * ((2*a+1)^2*w) = (2*a+1)^2 * ((2*a+1)^(2*k+1)+1) := by
        rw [eqn]; ring
      rw [h2]
      ring

/-- Exponent `4*k+1`: the odd parts of `σ (p^e)` and `p^e+1` differ by the sign of `2*k+1`. -/
private theorem pp_one {p : ℕ} (k : ℕ) (hp : p.Prime) (ho : p % 2 = 1) :
    ∃ D N : ℕ, D % 4 = 1 ∧ σ 1 (p^(4*k+1)) * D = (p^(4*k+1)+1) * N ∧
      N % 4 = (2*k+1) % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2*a+1 := ⟨p/2, by omega⟩
  obtain ⟨w, hw, eqn⟩ := odd_cofactor a (2*k)
  refine ⟨w, ∑ l ∈ Finset.range (2*k+1), ((2*a+1)^2)^l, ?_, ?_, ?_⟩
  · split_ifs at hw <;> omega
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, show 4*k+1+1 = 2*(2*k+1) by ring,
      geom_split, geom2, show 4*k+1 = 2*(2*k)+1 by ring, eqn]
    ring
  · exact sum_one_mod _ _ (fun l => by
      show ((2*a+1)^2)^l % 4 = 1
      have := pow_even_mod (2*a+1) l (by omega)
      rw [← pow_mul]
      omega)

/-- Exponent `16*i+7`: `σ (p^e)` has two more factors 2 than `p^e+1`, and the odd parts differ by
the sign of `2*i+1` times the sign of `p`. -/
private theorem pp_q {p : ℕ} (i : ℕ) (hp : p.Prime) (ho : p % 2 = 1) :
    ∃ D Y : ℕ, (D % 4 = if p % 4 = 1 then 1 else 3) ∧
      σ 1 (p^(16*i+7)) * D = 4 * (p^(16*i+7)+1) * Y ∧ Y % 4 = (2*i+1) % 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2*a+1 := ⟨p/2, by omega⟩
  obtain ⟨w, hw, eqn⟩ := odd_cofactor a (8*i+3)
  have h2 : (2*a+1)^2 % 8 = 1 := pow_even_mod (2*a+1) 1 (by omega)
  have h4 : (2*a+1)^4 % 8 = 1 := pow_even_mod (2*a+1) 2 (by omega)
  obtain ⟨w2, hw2, e2⟩ : ∃ w2, w2 % 4 = 1 ∧ (2*a+1)^2+1 = 2*w2 :=
    ⟨((2*a+1)^2+1)/2, by omega, by omega⟩
  obtain ⟨w4, hw4, e4⟩ : ∃ w4, w4 % 4 = 1 ∧ (2*a+1)^4+1 = 2*w4 :=
    ⟨((2*a+1)^4+1)/2, by omega, by omega⟩
  have hG : (∑ l ∈ Finset.range (2*i+1), ((2*a+1)^8)^l) % 4 = (2*i+1) % 4 :=
    sum_one_mod _ _ (fun l => by
      show ((2*a+1)^8)^l % 4 = 1
      have := pow_even_mod (2*a+1) (4*l) (by omega)
      rw [← pow_mul, show 8*l = 2*(4*l) by ring]
      omega)
  refine ⟨w, w2 * w4 * ∑ l ∈ Finset.range (2*i+1), ((2*a+1)^8)^l, ?_, ?_, ?_⟩
  · split_ifs at hw ⊢ <;> omega
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, show 16*i+7+1 = 8*(2*i+1) by ring,
      geom_split, geom8, show 16*i+7 = 2*(8*i+3)+1 by ring, eqn, e2, e4]
    ring
  · have h := Nat.ModEq.mul (Nat.ModEq.mul (show Nat.ModEq 4 w2 1 from hw2)
      (show Nat.ModEq 4 w4 1 from hw4)) (show Nat.ModEq 4 _ (2*i+1) from hG)
    rw [one_mul, one_mul] at h
    exact h

/-- An even exponent: `p^e+1` is twice a number `1 mod 4`, and `σ (p^e)` is `e+1 mod 4` for
`p = 1 mod 4` and `1 mod 4` for `p = 3 mod 4`. -/
private theorem pp_even {p e : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (he : Even e) :
    ∃ w : ℕ, w % 4 = 1 ∧ p^e + 1 = 2 * w ∧
      σ 1 (p^e) % 4 = if p % 4 = 1 then (e+1) % 4 else 1 := by
  obtain ⟨c, rfl⟩ := he
  have h8 : p^(c+c) % 8 = 1 := by
    rw [← two_mul]
    exact pow_even_mod p c ho
  refine ⟨(p^(c+c)+1)/2, by omega, by omega, ?_⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  clear h8
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : p^(c+c+1) % 4 = p % 4 := by
      have := pow_even_mod p c ho
      have h' : p^(2*c) % 4 = 1 := by omega
      rw [← two_mul, pow_succ, Nat.mul_mod, h']
      omega
    have h2 : p^(c+c+2) % 4 = 1 := by
      have := pow_even_mod p (c+1) ho
      rw [show c+c+2 = 2*(c+1) by ring]
      omega
    rw [show c+1+(c+1)+1 = (c+c+1)+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    split_ifs at ih ⊢ <;> omega

/-- The part of `m` all of whose exponents are `1 mod 4`: both sides have the same factors 2,
and the odd parts differ by the product of the signs, `-1` for each exponent `5 mod 8`. If all
exponents are `1` the two sides are equal. -/
private theorem others (n : ℕ) (ho : Odd n)
    (h : ∀ s : ℕ, s.Prime → s ∣ n → n.factorization s % 4 = 1) :
    ∃ X Y : ℕ, X % 4 = 1 ∧ σ 1 n * X = usigma n * Y ∧
      Nat.ModEq 4 Y (n.factorization.prod (fun _ e => if e % 8 = 5 then 3 else 1)) ∧
      ((∀ s : ℕ, n.factorization s ≤ 1) → σ 1 n = usigma n) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    exact ⟨1, 1, rfl, by decide, by rw [Nat.factorization_one, Finsupp.prod_zero_index],
      fun _ => by decide⟩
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
    have op : p % 2 = 1 := Nat.odd_iff.1 (hodd.1.of_dvd_nat (dvd_pow_self p hn.ne'))
    have h4 : n % 4 = 1 := by
      have h0 := h p hp ((dvd_pow_self p hn.ne').mul_right a)
      rwa [hfp] at h0
    obtain ⟨k, rfl⟩ : ∃ k, n = 4*k+1 := ⟨n/4, by omega⟩
    obtain ⟨D, N, hD, hDN, hN⟩ := pp_one k hp op
    obtain ⟨X, Y, hX, hXY, hY, hsf⟩ := ih hodd.2 (by
      intro q hq hqa
      have hne : q ≠ p := by
        rintro rfl
        exact hpa hqa
      rw [← hfs q hne]
      exact h q hq (hqa.mul_left _))
    have co := (hp.coprime_iff_not_dvd.2 hpa).pow_left (4*k+1)
    have hσ : σ 1 (p^(4*k+1)*a) = σ 1 (p^(4*k+1)) * σ 1 a :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
    have hus : usigma (p^(4*k+1)*a) = usigma a * (p^(4*k+1)+1) := by
      rw [mul_comm (p^(4*k+1)) a]
      exact unitarySum (Nat.pos_of_ne_zero ha) ((isPrimePow_nat_iff _).2 ⟨p, _, hp, hn, rfl⟩) co
    have hdis : Disjoint (p^(4*k+1)).factorization.support a.factorization.support := by
      rw [Nat.support_factorization, Nat.support_factorization]
      exact co.disjoint_primeFactors
    have h0 : (fun (_ : ℕ) (e : ℕ) => if e % 8 = 5 then 3 else 1) p 0 = 1 := by simp
    have hprod : (p^(4*k+1)*a).factorization.prod (fun _ e => if e % 8 = 5 then 3 else 1)
        = (if (4*k+1) % 8 = 5 then 3 else 1)
          * a.factorization.prod (fun _ e => if e % 8 = 5 then 3 else 1) := by
      rw [Nat.factorization_mul_of_coprime co, Finsupp.prod_add_index_of_disjoint hdis,
        hp.factorization_pow, Finsupp.prod_single_index h0]
    refine ⟨D*X, N*Y, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_mod, hD, hX]
    · rw [hσ, hus]
      calc σ 1 (p^(4*k+1)) * σ 1 a * (D*X)
          = (σ 1 (p^(4*k+1)) * D) * (σ 1 a * X) := by ring
        _ = ((p^(4*k+1)+1) * N) * (usigma a * Y) := by rw [hDN, hXY]
        _ = usigma a * (p^(4*k+1)+1) * (N*Y) := by ring
    · rw [hprod]
      refine Nat.ModEq.mul ?_ hY
      show N % 4 = (if (4*k+1) % 8 = 5 then 3 else 1) % 4
      split_ifs <;> omega
    · intro hall
      have hn1 : 4*k+1 = 1 := by
        have := hall p
        rw [hfp] at this
        omega
      have ha' := hsf (fun s => by
        by_cases hs : s = p
        · rw [hs, hd]
          exact Nat.zero_le 1
        · rw [← hfs s hs]
          exact hall s)
      have hs1 : σ 1 (p^1) = p^1 + 1 := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
        show ∑ k ∈ Finset.range 2, p^k = p^1 + 1
        rw [geom2, pow_one]
      rw [hn1] at hσ hus ⊢
      rw [hσ, hus, ha', hs1, mul_comm]

/-- Splitting off the full power of a prime `q` dividing `m`. -/
private theorem peel {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (he : m.factorization q ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ n ∣ m ∧ n.factorization = m.factorization.erase q ∧
      σ 1 m = σ 1 (q^m.factorization q) * σ 1 n ∧
      usigma m = usigma n * (q^m.factorization q + 1) := by
  have h := Nat.ordProj_mul_ordCompl_eq_self m q
  have co := (Nat.coprime_ordCompl hq hm).pow_left (m.factorization q)
  refine ⟨m / q^m.factorization q, (Nat.ordCompl_pos q hm).ne', Nat.ordCompl_dvd m q,
    Nat.factorization_ordCompl m q, ?_, ?_⟩
  · conv_lhs => rw [← h]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime co
  · conv_lhs => rw [← h, mul_comm]
    exact unitarySum (Nat.ordCompl_pos q hm)
      ((isPrimePow_nat_iff _).2 ⟨q, _, hq, Nat.pos_of_ne_zero he, rfl⟩) co

/-- Two different odd primes are too small: `σ (q^a) * σ (r^b) < 2 * (q^a+1) * (r^b+1)`. -/
private theorem size_bound {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (oq : q % 2 = 1) (orr : r % 2 = 1) (a b : ℕ)
    (h : σ 1 (r^b) * σ 1 (q^a) = 2 * ((q^a+1) * (r^b+1))) : False := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq,
    ArithmeticFunction.sigma_one_apply_prime_pow hr] at h
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  obtain ⟨t, rfl⟩ : ∃ t, q = t+1 := ⟨q-1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, r = u+1 := ⟨r-1, by omega⟩
  have gq : (∑ k ∈ Finset.range (a+1), (t+1)^k) * t + 1 = (t+1)^a * (t+1) := by
    rw [geom_pred, pow_succ]
  have gr : (∑ k ∈ Finset.range (b+1), (u+1)^k) * u + 1 = (u+1)^b * (u+1) := by
    rw [geom_pred, pow_succ]
  generalize (∑ k ∈ Finset.range (a+1), (t+1)^k) = Sq at h gq
  generalize (∑ k ∈ Finset.range (b+1), (u+1)^k) = Sr at h gr
  generalize (t+1)^a = Q at h gq
  generalize (u+1)^b = R at h gr
  have h1 : Sq * t < Q * (t+1) := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) gq
  have h2 : Sr * u < R * (u+1) := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) gr
  have h3 : (Sq*t) * (Sr*u) < (Q*(t+1)) * (R*(u+1)) := Nat.mul_lt_mul'' h1 h2
  have h4 : (Sq*t) * (Sr*u) = t*u*(2*((Q+1)*(R+1))) := by
    rw [← h]
    ring
  rw [h4] at h3
  have h5 : (t+1)*(u+1) ≤ 2*(t*u) := by
    rcases (by omega : 4 ≤ t ∧ 2 ≤ u ∨ 2 ≤ t ∧ 4 ≤ u) with ⟨ht, hu⟩ | ⟨ht, hu⟩
    · obtain ⟨t', rfl⟩ : ∃ t', t = t'+4 := ⟨t-4, by omega⟩
      obtain ⟨u', rfl⟩ : ∃ u', u = u'+2 := ⟨u-2, by omega⟩
      nlinarith [Nat.zero_le (t'*u')]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t'+2 := ⟨t-2, by omega⟩
      obtain ⟨u', rfl⟩ : ∃ u', u = u'+4 := ⟨u-4, by omega⟩
      nlinarith [Nat.zero_le (t'*u')]
  have h6 : Q*(t+1)*(R*(u+1)) ≤ t*u*(2*((Q+1)*(R+1))) :=
    calc Q*(t+1)*(R*(u+1)) = (t+1)*(u+1)*(Q*R) := by ring
      _ ≤ 2*(t*u)*(Q*R) := Nat.mul_le_mul_right _ h5
      _ ≤ 2*(t*u)*((Q+1)*(R+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      _ = t*u*(2*((Q+1)*(R+1))) := by ring
  exact absurd h3 (not_lt.2 h6)

/-- Both results at once: the third prime, and the congruence of the odd parts modulo 4. -/
private theorem core {m q i r : ℕ} (ho : Odd m) (hq : m.factorization q = 16*i+7)
    (hr : r.Prime) (hrm : r ∣ m) (her : Even (m.factorization r))
    (hoth : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → m.factorization p % 4 = 1)
    (hA : A m) :
    (∃ s : ℕ, s.Prime ∧ s ∣ m ∧ s ≠ q ∧ s ≠ r ∧ m.factorization s ≠ 1) ∧
    Nat.ModEq 4 (if q % 4 = 1 then 1 else 3)
      ((if r % 4 = 1 then m.factorization r + 1 else 1) * (2*i+1)
        * m.factorization.prod (fun _ e => if e % 8 = 5 then 3 else 1)) := by
  have hm : m ≠ 0 := hA.1.ne'
  have hqp : q.Prime := by
    by_contra hnp
    have := Nat.factorization_eq_zero_of_not_prime m hnp
    omega
  have hqm : q ∣ m := Nat.dvd_of_factorization_pos (by omega)
  have hqr : q ≠ r := by
    rintro rfl
    obtain ⟨c, hc⟩ := her
    omega
  have oq : q % 2 = 1 := Nat.odd_iff.1 (ho.of_dvd_nat hqm)
  have orr : r % 2 = 1 := Nat.odd_iff.1 (ho.of_dvd_nat hrm)
  have her0 : m.factorization r ≠ 0 := (hr.factorization_pos_of_dvd hm hrm).ne'
  obtain ⟨m₁, hm1, hd1, hf1, hσ1, hu1⟩ := peel hm hr her0
  have hq1 : m₁.factorization q = 16*i+7 := by rw [hf1, Finsupp.erase_ne hqr, hq]
  obtain ⟨m₂, hm2, hd2, hf2, hσ2, hu2⟩ := peel hm1 hqp (by omega)
  rw [hq1] at hσ2 hu2
  have hfe : ∀ s : ℕ, s ≠ q → s ≠ r → m₂.factorization s = m.factorization s := by
    intro s hsq hsr
    rw [hf2, Finsupp.erase_ne hsq, hf1, Finsupp.erase_ne hsr]
  have hfq : m₂.factorization q = 0 := by rw [hf2, Finsupp.erase_same]
  have hfr : m₂.factorization r = 0 := by
    rw [hf2, Finsupp.erase_ne hqr.symm, hf1, Finsupp.erase_same]
  have hdm : m₂ ∣ m := hd2.trans hd1
  obtain ⟨X, Y, hX, hXY, hY, hsf⟩ := others m₂ (ho.of_dvd_nat hdm) (by
    intro s hs hsd
    have hpos := (hs.factorization_pos_of_dvd hm2 hsd).ne'
    have hsq : s ≠ q := by
      rintro rfl
      exact hpos hfq
    have hsr : s ≠ r := by
      rintro rfl
      exact hpos hfr
    rw [hfe s hsq hsr]
    exact hoth s hs (hsd.trans hdm) hsq hsr)
  obtain ⟨w, hw, ew, hσr⟩ := pp_even hr orr her
  obtain ⟨D, Yq, hD, eqq, hYq⟩ := pp_q i hqp oq
  have hpos : 0 < 2 * usigma m := by
    rw [← hA.2]
    exact ArithmeticFunction.sigma_pos 1 m hm
  have hU : 0 < usigma m₂ := by
    rcases Nat.eq_zero_or_pos (usigma m₂) with h0 | h0
    · rw [hu1, hu2, h0] at hpos
      simp at hpos
    · exact h0
  constructor
  · by_contra hno
    have hall : ∀ s : ℕ, m₂.factorization s ≤ 1 := by
      intro s
      by_cases hsq : s = q
      · rw [hsq, hfq]
        exact Nat.zero_le 1
      by_cases hsr : s = r
      · rw [hsr, hfr]
        exact Nat.zero_le 1
      rw [hfe s hsq hsr]
      by_cases hsp : s.Prime
      · by_cases hsd : s ∣ m
        · by_contra hgt
          exact hno ⟨s, hsp, hsd, hsq, hsr, by omega⟩
        · rw [Nat.factorization_eq_zero_of_not_dvd hsd]
          exact Nat.zero_le 1
      · rw [Nat.factorization_eq_zero_of_not_prime m hsp]
        exact Nat.zero_le 1
    have hsu := hsf hall
    have e3 : σ 1 (r^m.factorization r) * σ 1 (q^(16*i+7)) * usigma m₂
        = 2 * ((q^(16*i+7)+1) * (r^m.factorization r+1)) * usigma m₂ :=
      calc σ 1 (r^m.factorization r) * σ 1 (q^(16*i+7)) * usigma m₂
          = σ 1 (r^m.factorization r) * (σ 1 (q^(16*i+7)) * σ 1 m₂) := by
            rw [hsu]
            ring
        _ = 2 * (usigma m₂ * (q^(16*i+7)+1) * (r^m.factorization r+1)) := by
            rw [← hσ2, ← hσ1, hA.2, hu1, hu2]
        _ = 2 * ((q^(16*i+7)+1) * (r^m.factorization r+1)) * usigma m₂ := by ring
    exact size_bound hqp hr hqr oq orr (16*i+7) (m.factorization r)
      (Nat.eq_of_mul_eq_mul_right hU e3)
  · have key : 4 * (q^(16*i+7)+1) * usigma m₂ * (σ 1 (r^m.factorization r) * Yq * Y)
        = 4 * (q^(16*i+7)+1) * usigma m₂ * (w * D * X) :=
      calc 4 * (q^(16*i+7)+1) * usigma m₂ * (σ 1 (r^m.factorization r) * Yq * Y)
          = σ 1 (r^m.factorization r) * (4 * (q^(16*i+7)+1) * Yq) * (usigma m₂ * Y) := by ring
        _ = σ 1 (r^m.factorization r) * (σ 1 (q^(16*i+7)) * D) * (σ 1 m₂ * X) := by
            rw [eqq, hXY]
        _ = σ 1 (r^m.factorization r) * (σ 1 (q^(16*i+7)) * σ 1 m₂) * (D * X) := by ring
        _ = 2 * (usigma m₂ * (q^(16*i+7)+1) * (2 * w)) * (D * X) := by
            rw [← hσ2, ← hσ1, hA.2, hu1, hu2, ew]
        _ = 4 * (q^(16*i+7)+1) * usigma m₂ * (w * D * X) := by ring
    have key2 : σ 1 (r^m.factorization r) * Yq * Y = w * D * X :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) hU) key
    have n1 : ¬ m.factorization r % 8 = 5 := by
      obtain ⟨c, hc⟩ := her
      omega
    have n2 : ¬ (16*i+7) % 8 = 5 := by omega
    have e1 := Finsupp.mul_prod_erase m.factorization r
      (fun _ e => if e % 8 = 5 then 3 else 1) (Finsupp.mem_support_iff.2 her0)
    have e2 := Finsupp.mul_prod_erase m₁.factorization q
      (fun _ e => if e % 8 = 5 then 3 else 1) (Finsupp.mem_support_iff.2 (by omega))
    rw [hq1] at e2
    simp only [if_neg n1, one_mul] at e1
    simp only [if_neg n2, one_mul] at e2
    rw [← hf1] at e1
    rw [← hf2] at e2
    rw [← e1, ← e2]
    have hD' : Nat.ModEq 4 D (if q % 4 = 1 then 1 else 3) := by
      unfold Nat.ModEq
      split_ifs at hD ⊢ <;> omega
    have hσr' : Nat.ModEq 4 (σ 1 (r^m.factorization r))
        (if r % 4 = 1 then m.factorization r + 1 else 1) := by
      unfold Nat.ModEq
      split_ifs at hσr ⊢ <;> omega
    have hl := Nat.ModEq.mul (Nat.ModEq.mul (show Nat.ModEq 4 w 1 from hw) hD')
      (show Nat.ModEq 4 X 1 from hX)
    have hrr := Nat.ModEq.mul (Nat.ModEq.mul hσr' (show Nat.ModEq 4 Yq (2*i+1) from hYq)) hY
    rw [key2] at hrr
    rw [one_mul, mul_one] at hl
    exact hl.symm.trans hrr

/-- **A third prime.** In the Euler-like form some prime other than `q` and `r` has an exponent
different from `1`: two odd primes cannot bring `σ m / usigma m` up to `2`. -/
theorem third_prime {m q i r : ℕ} (ho : Odd m) (hq : m.factorization q = 16*i+7)
    (hr : r.Prime) (hrm : r ∣ m) (her : Even (m.factorization r))
    (hoth : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → m.factorization p % 4 = 1)
    (hA : A m) :
    ∃ s : ℕ, s.Prime ∧ s ∣ m ∧ s ≠ q ∧ s ≠ r ∧ m.factorization s ≠ 1 :=
  (core ho hq hr hrm her hoth hA).1

/-- **The odd parts modulo 4.** In the Euler-like form let `N` be `i`, plus one if `r = 1 mod 4`
has an exponent `2 mod 4`, plus the number of primes of exponent `5 mod 8`. Then `N` is even if
`q = 1 mod 4` and odd if `q = 3 mod 4`. -/
theorem mod_four_law {m q i r : ℕ} (ho : Odd m) (hq : m.factorization q = 16*i+7)
    (hr : r.Prime) (hrm : r ∣ m) (her : Even (m.factorization r))
    (hoth : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → m.factorization p % 4 = 1)
    (hA : A m) :
    (q % 4 = 1 → Even (i + (if r % 4 = 1 ∧ m.factorization r % 4 = 2 then 1 else 0) +
      (m.primeFactors.filter (fun p => m.factorization p % 8 = 5)).card)) ∧
    (q % 4 = 3 → Odd (i + (if r % 4 = 1 ∧ m.factorization r % 4 = 2 then 1 else 0) +
      (m.primeFactors.filter (fun p => m.factorization p % 8 = 5)).card)) := by
  have law := (core ho hq hr hrm her hoth hA).2
  have hP : m.factorization.prod (fun _ e => if e % 8 = 5 then 3 else 1)
      = 3 ^ (m.primeFactors.filter (fun p => m.factorization p % 8 = 5)).card := by
    simp [Finsupp.prod, Finset.prod_ite]
  rw [hP] at law
  have h1 : (if r % 4 = 1 then m.factorization r + 1 else 1) % 4
      = 1 + 2 * ((if r % 4 = 1 ∧ m.factorization r % 4 = 2 then 1 else 0) % 2) := by
    obtain ⟨c, hc⟩ := her
    split_ifs <;> omega
  have h2 : (2*i+1) % 4 = 1 + 2*(i%2) := by omega
  have h3 := sign_mul (sign_mul h1 h2)
    (three_pow (m.primeFactors.filter (fun p => m.factorization p % 8 = 5)).card)
  unfold Nat.ModEq at law
  rw [h3] at law
  rw [Nat.even_iff, Nat.odd_iff]
  constructor <;> intro hq4 <;> split_ifs at law ⊢ <;> omega

/-- The Euler-like form with `q = 1 mod 4`: `q` has exponent `16*i+7`, `r` is the prime of even
exponent, all other exponents are `1 mod 4`, a third prime `s` has exponent `4*k+5`, and `i`,
plus one if `r = 1 mod 4` has an exponent `2 mod 4`, plus the number of primes of exponent
`5 mod 8`, is even. -/
def H1 : Prop := ∀ m q i r s k : ℕ, Odd m → m.factorization q = 16*i+7 → r.Prime → r ∣ m →
  Even (m.factorization r) →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → m.factorization p % 4 = 1) →
  m.factorization s = 4*k+5 → q % 4 = 1 →
  Even (i + (if r % 4 = 1 ∧ m.factorization r % 4 = 2 then 1 else 0) +
    (m.primeFactors.filter (fun p => m.factorization p % 8 = 5)).card) → ¬ A m

/-- The Euler-like form with `q = 3 mod 4`: as before, but now `i`, plus one if `r = 1 mod 4`
has an exponent `2 mod 4`, plus the number of primes of exponent `5 mod 8`, is odd. -/
def H2 : Prop := ∀ m q i r s k : ℕ, Odd m → m.factorization q = 16*i+7 → r.Prime → r ∣ m →
  Even (m.factorization r) →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≠ q → p ≠ r → m.factorization p % 4 = 1) →
  m.factorization s = 4*k+5 → q % 4 = 3 →
  Odd (i + (if r % 4 = 1 ∧ m.factorization r % 4 = 2 then 1 else 0) +
    (m.primeFactors.filter (fun p => m.factorization p % 8 = 5)).card) → ¬ A m

theorem main : H1 → H2 → OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro one three m q i r ho hq hr hrm her hoth hA
  obtain ⟨s, hs, hsm, hsq, hsr, hs1⟩ := third_prime ho hq hr hrm her hoth hA
  have h4 := hoth s hs hsm hsq hsr
  obtain ⟨k, hk⟩ : ∃ k, m.factorization s = 4*k+5 := ⟨(m.factorization s - 5)/4, by omega⟩
  obtain ⟨l1, l3⟩ := mod_four_law ho hq hr hrm her hoth hA
  have oq : q % 2 = 1 :=
    Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_factorization_pos (by omega)))
  rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h
  · exact one m q i r s k ho hq hr hrm her hoth hk h (l1 h) hA
  · exact three m q i r s k ho hq hr hrm her hoth hk h (l3 h) hA

end OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H2_R1_H1_R1_H1_R1
