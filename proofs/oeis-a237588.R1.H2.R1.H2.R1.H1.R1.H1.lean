import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a237588.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @para1lel

/-!
An odd square supported on three primes above 3 cannot have 3σ(u)+1=4u.
We use the geometric sum bounds of the parent reduction. For fixed small
bases, truncating at exponent 2, 4 or 6 from below and using an exact
value or an infinite geometric series from above puts the largest prime
between two explicit cutoffs. The only surviving triple is (7,13,19),
where splitting the third exponent finishes the argument.
-/

namespace ThreeBases
open ArithmeticFunction Finset OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1

private def Eqn (x y z : ℕ) : Prop :=
  3 * (sigma 1 x * sigma 1 y * sigma 1 z) + 1 = 4 * (x*y*z)

-- Bounds are stored as a denominator and numerator, using only natural numbers.
private def Lower (x d n : ℕ) : Prop := n*x ≤ d*sigma 1 x
private def Upper (x d n : ℕ) : Prop := d ≤ x ∧ d*sigma 1 x ≤ n*x

private def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo p k + p^(k+1)

private lemma exactSum {p : ℕ} (hp : p.Prime) (a : ℕ) : sigma 1 (p^a) = geo p a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp [geo]
  | succ a ih => rw [sum_range_succ, ih, geo]

private lemma geoSucc (p a : ℕ) : geo p (a+1) = p * geo p a + 1 := by
  induction a with
  | zero => simp [geo, add_comm]
  | succ a ih =>
    calc
      _ = geo p (a+1) + p^(a+1+1) := rfl
      _ = _ := by
        nth_rw 1 [ih]
        rw [show geo p (a+1) = geo p a + p^(a+1) from rfl, pow_succ p (a+1)]
        ring

private lemma fixed {p : ℕ} (hp : p.Prime) (a : ℕ) : Upper (p^a) (p^a) (geo p a) := by
  refine ⟨le_rfl, ?_⟩
  rw [exactSum hp, mul_comm]

private lemma truncation {p e : ℕ} (hp : p.Prime) (k : ℕ) (he : k ≤ e) :
    Lower (p^e) (p^k) (geo p k) := by
  unfold Lower
  rw [exactSum hp]
  induction e, he using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ e _ ih =>
    rw [geoSucc p e, pow_succ]
    calc
      _ = (geo p k * p^e)*p := by ring
      _ ≤ (p^k * geo p e)*p := Nat.mul_le_mul_right _ ih
      _ ≤ _ := by rw [mul_add]; exact le_trans (le_of_eq (by ring : p^k * geo p e * p = p^k * (p * geo p e))) (Nat.le_add_right _ _)

private lemma limit {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (B : ℕ)
    (hB : 1 < B) (hle : B ≤ p) : Upper (p^e) (B-1) B := by
  have := Nat.le_self_pow (by omega : e ≠ 0) p
  exact ⟨by omega, (sigmaPowerUpper (e := e) hp hB hle).le⟩

private lemma atMost {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (B : ℕ) (hle : p ≤ B) :
    Lower (p^e) (B^2) (B^2+B+1) := by
  unfold Lower
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos 2)
  have sqle : p^2 ≤ B^2 := Nat.pow_le_pow_left hle _
  have cross : B*p^2 ≤ B^2*p := by
    simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using
      Nat.mul_le_mul_left (B*p) hle
  have h : (B^2+B+1)*p^2 ≤ B^2*(p^2+p+1) := by
    rw [add_mul, add_mul, one_mul, mul_add, mul_add, mul_one]
    omega
  calc
    _ = ((B^2+B+1)*p^2)*p^e := by ring
    _ ≤ B^2*(p^2+p+1)*p^e := Nat.mul_le_mul_right _ h
    _ = B^2*((p^2+p+1)*p^e) := by ring
    _ ≤ B^2*(p^2*sigma 1 (p^e)) := Nat.mul_le_mul_left _ (sigmaPowerLower hp he)
    _ = _ := by ring

private lemma abundant {x y z a b c u v w : ℕ} (eqn : Eqn x y z)
    (hx : Lower x a u) (hy : Lower y b v) (hz : Lower z c w)
    (h : 4 * (a*b*c) ≤ 3 * (u*v*w)) (hd : 0 < a*b*c) : False := by
  have hprod : u*v*w*(x*y*z) ≤ a*b*c*(sigma 1 x * sigma 1 y * sigma 1 z) := by
    unfold Lower at hx hy hz
    convert Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz using 1 <;> ring
  have hbad : 4*(a*b*c)*(x*y*z) ≤ 3*(a*b*c)*(sigma 1 x * sigma 1 y * sigma 1 z) := by
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [mul_assoc 3, mul_assoc 3]
    exact Nat.mul_le_mul_left 3 hprod
  unfold Eqn at eqn
  have hscaled := congrArg (fun t => (a*b*c)*t) eqn
  linarith only [hbad, hscaled, hd]

private lemma deficient {x y r e a b u v : ℕ} (eqn : Eqn x y (r^e))
    (hx : Upper x a u) (hy : Upper y b v) (hr : r.Prime) (he : 1 ≤ e)
    (B : ℕ) (hB : 1 < B) (hle : B ≤ r) (h : 3 * (u*v*B) < 4 * (a*b*(B-1))) : False := by
  have hz := limit hr he B hB hle
  have hprod : a*b*(B-1)*(sigma 1 x * sigma 1 y * sigma 1 (r^e)) ≤ u*v*B*(x*y*r^e) := by
    convert Nat.mul_le_mul (Nat.mul_le_mul hx.2 hy.2) hz.2 using 1 <;> ring
  unfold Eqn at eqn
  have hxy : 0 < x*y := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, zero_mul, mul_zero] at eqn
    omega
  have hden : a*b*(B-1) < x*y*r^e :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul hx.1 hy.1)
      (lt_of_lt_of_le (show B-1 < r by omega) (Nat.le_self_pow (by omega) r)) hxy
  have hg := Nat.mul_le_mul_right (x*y*r^e) (show 3*(u*v*B)+1 ≤ 4*(a*b*(B-1)) from h)
  have hscaled := congrArg (fun t => (a*b*(B-1))*t) eqn
  linarith only [hprod, hden, hg, hscaled]

-- A gap between A and B is harmless if there is no prime in the gap.
private lemma fence {x y r e a b u v d f i j : ℕ} (eqn : Eqn x y (r^e))
    (hr : r.Prime) (he : 2 ≤ e) (lx : Lower x a u) (ly : Lower y b v)
    (ux : Upper x d i) (uy : Upper y f j) (A B : ℕ)
    (hlo : 4*(a*b*A^2) ≤ 3*(u*v*(A^2+A+1))) (hd : 0 < a*b*A^2)
    (hhi : 3*(i*j*B) < 4*(d*f*(B-1))) (hB : 1 < B) (hs : r ≤ A ∨ B ≤ r) : False := by
  rcases hs with h | h
  · exact abundant eqn lx ly (atMost hr he A h) hlo hd
  · exact deficient eqn ux uy hr (by omega) B hB h hhi

private lemma fiveSeventeen {r a b c : ℕ} (hr : r.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ea : Even a) (eb : Even b)
    (eqn : Eqn (5^a) (17^b) (r^c)) : False := by
  have hp : Nat.Prime 5 := by decide
  have hq : Nat.Prime 17 := by decide
  obtain ⟨i, hi⟩ := ea
  obtain ⟨j, hj⟩ := eb
  rcases (show a = 2 ∨ a = 4 ∨ 6 ≤ a by omega) with h | h | h
  · subst h
    by_cases h2 : b = 2
    · subst h2
      exact fence eqn hr hc (truncation hp 2 (by omega)) (truncation hq 2 (by omega))
        (fixed hp 2) (fixed hq 2)
        82 83 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact fence eqn hr hc (truncation hp 2 (by omega)) (truncation hq 4 (by omega))
        (fixed hp 2) (limit hq (by omega) 17 (by decide) le_rfl)
        84 85 (by decide) (by decide) (by decide) (by decide) (by omega)
  · subst h
    by_cases h2 : b = 2
    · subst h2
      exact fence eqn hr hc (truncation hp 4 (by omega)) (truncation hq 2 (by omega))
        (fixed hp 4) (fixed hq 2)
        225 226 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact fence eqn hr hc (truncation hp 4 (by omega)) (truncation hq 4 (by omega))
        (fixed hp 4) (limit hq (by omega) 17 (by decide) le_rfl)
        236 237 (by decide) (by decide) (by decide) (by decide) (by omega)
  · by_cases h2 : b = 2
    · subst h2
      exact fence eqn hr hc (truncation hp 6 (by omega)) (truncation hq 2 (by omega))
        (limit hp (by omega) 5 (by decide) le_rfl) (fixed hq 2)
        242 244 (by decide) (by decide) (by decide) (by decide) (by
          by_contra! gap
          obtain ⟨h₁,h₂⟩ := gap
          interval_cases r <;> norm_num at hr)
    · exact fence eqn hr hc (truncation hp 6 (by omega)) (truncation hq 4 (by omega))
        (limit hp (by omega) 5 (by decide) le_rfl) (limit hq (by omega) 17 (by decide) le_rfl)
        255 257 (by decide) (by decide) (by decide) (by decide) (by
          by_contra! gap
          obtain ⟨h₁,h₂⟩ := gap
          interval_cases r <;> norm_num at hr)

private lemma five {q r a b c : ℕ} (hq : q.Prime) (hr : r.Prime) (hpq : 5 < q) (hqr : q < r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ea : Even a) (eb : Even b)
    (eqn : Eqn (5^a) (q^b) (r^c)) : False := by
  have hp : Nat.Prime 5 := by decide
  by_cases small : q ≤ 13
  · exact abundant eqn (truncation hp 2 ha) (atMost hq hb 13 small)
      (truncation hr 0 (Nat.zero_le _)) (by norm_num [geo]) (by norm_num)
  have qs : q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ 31 ≤ q := by
    by_contra! h
    have lo : 14 ≤ q := by omega
    have hi : q ≤ 30 := by omega
    interval_cases q <;> first | omega | norm_num at hq
  obtain ⟨i, hi⟩ := ea
  rcases qs with h | h | h | h | h
  · subst q
    exact fiveSeventeen hr ha hb hc ⟨i, hi⟩ eb eqn
  · subst q
    by_cases h2 : a = 2
    · subst h2
      exact fence eqn hr hc (truncation hp 2 (by omega)) (truncation hq 2 (by omega))
        (fixed hp 2) (limit hq (by omega) 19 (by decide) le_rfl)
        54 55 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact fence eqn hr hc (truncation hp 4 (by omega)) (truncation hq 2 (by omega))
        (limit hp (by omega) 5 (by decide) le_rfl) (limit hq (by omega) 19 (by decide) le_rfl)
        91 97 (by decide) (by decide) (by decide) (by decide) (by
          by_contra! gap
          obtain ⟨h₁,h₂⟩ := gap
          interval_cases r <;> norm_num at hr)
  · subst q
    by_cases h2 : a = 2
    · subst h2
      exact fence eqn hr hc (truncation hp 2 (by omega)) (truncation hq 2 (by omega))
        (fixed hp 2) (limit hq (by omega) 23 (by decide) le_rfl)
        35 37 (by decide) (by decide) (by decide) (by decide) (by
          by_contra! gap
          obtain ⟨h₁,h₂⟩ := gap
          interval_cases r <;> norm_num at hr)
    · exact fence eqn hr hc (truncation hp 4 (by omega)) (truncation hq 2 (by omega))
        (limit hp (by omega) 5 (by decide) le_rfl) (limit hq (by omega) 23 (by decide) le_rfl)
        49 51 (by decide) (by decide) (by decide) (by decide) (by
          by_contra! gap
          obtain ⟨h₁,h₂⟩ := gap
          interval_cases r <;> norm_num at hr)
  · subst q
    by_cases h2 : a = 2
    · subst h2
      exact fence eqn hr hc (truncation hp 2 (by omega)) (truncation hq 2 (by omega))
        (fixed hp 2) (limit hq (by omega) 29 (by decide) le_rfl)
        27 28 (by decide) (by decide) (by decide) (by decide) (by omega)
    · exact fence eqn hr hc (truncation hp 4 (by omega)) (truncation hq 2 (by omega))
        (limit hp (by omega) 5 (by decide) le_rfl) (limit hq (by omega) 29 (by decide) le_rfl)
        34 35 (by decide) (by decide) (by decide) (by decide) (by omega)
  · have hr37 : 37 ≤ r := by
      by_contra! hlow
      have : 32 ≤ r := by omega
      interval_cases r <;> norm_num at hr
    exact deficient eqn (limit hp (by omega) 5 (by decide) le_rfl)
      (limit hq (by omega) 31 (by decide) h) hr (by omega) 37 (by decide) hr37 (by decide)

private lemma sevenThirteen {r a b c : ℕ} (hr : r.Prime) (hqr : 13 < r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ea : Even a) (eb : Even b) (ec : Even c)
    (eqn : Eqn (7^a) (13^b) (r^c)) : False := by
  have hp : Nat.Prime 7 := by decide
  have hq : Nat.Prime 13 := by decide
  obtain ⟨i, hi⟩ := ea
  obtain ⟨j, hj⟩ := eb
  obtain ⟨k, hk⟩ := ec
  by_cases ha2 : a = 2
  · subst ha2
    exact fence eqn hr hc (truncation hp 2 (by omega)) (truncation hq 2 (by omega))
      (fixed hp 2) (limit hq (by omega) 13 (by decide) le_rfl)
      18 19 (by decide) (by decide) (by decide) (by decide) (by omega)
  by_cases hb2 : b = 2
  · subst hb2
    by_cases hr20 : 20 ≤ r
    · exact deficient eqn (limit hp (by omega) 7 (by decide) le_rfl)
        (fixed hq 2) hr (by omega) 20 (by decide) hr20 (by decide)
    by_cases hr18 : r ≤ 18
    · exact abundant eqn (truncation hp 4 (by omega)) (truncation hq 2 le_rfl)
        (atMost hr hc 18 hr18) (by decide) (by decide)
    have req : r = 19 := by omega
    subst r
    by_cases hc2 : c = 2
    · subst hc2
      have rot : Eqn (13^2) (19^2) (7^a) := by
        unfold Eqn at eqn ⊢
        convert eqn using 1 <;> ring
      exact deficient rot (fixed hq 2) (fixed hr 2) hp (by omega) 7 (by decide) le_rfl (by decide)
    · exact abundant eqn (truncation hp 4 (by omega)) (truncation hq 2 le_rfl)
        (truncation hr 4 (by omega)) (by decide) (by decide)
  · exact fence eqn hr hc (truncation hp 4 (by omega)) (truncation hq 4 (by omega))
      (limit hp (by omega) 7 (by decide) le_rfl) (limit hq (by omega) 13 (by decide) le_rfl)
      19 20 (by decide) (by decide) (by decide) (by decide) (by omega)

private lemma seven {q r a b c : ℕ} (hq : q.Prime) (hr : r.Prime) (hpq : 7 < q) (hqr : q < r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ea : Even a) (eb : Even b) (ec : Even c)
    (eqn : Eqn (7^a) (q^b) (r^c)) : False := by
  have hp : Nat.Prime 7 := by decide
  have qs : q = 11 ∨ q = 13 ∨ 17 ≤ q := by
    by_contra! h
    have hi : q ≤ 16 := by omega
    interval_cases q <;> first | omega | norm_num at hq
  rcases qs with h | h | h
  · subst q
    exact fence eqn hr hc (truncation hp 2 (by omega)) (truncation hq 2 (by omega))
      (limit hp (by omega) 7 (by decide) le_rfl) (limit hq (by omega) 11 (by decide) le_rfl)
      24 27 (by decide) (by decide) (by decide) (by decide) (by
        by_contra! gap
        obtain ⟨h₁,h₂⟩ := gap
        interval_cases r <;> norm_num at hr)
  · subst q
    exact sevenThirteen hr hqr ha hb hc ea eb ec eqn
  · exact deficient eqn (limit hp (by omega) 7 (by decide) le_rfl)
      (limit hq (by omega) 17 (by decide) h) hr (by omega) 17 (by decide) (by omega) (by decide)

private lemma triple {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hpq : p < q) (hqr : q < r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ea : Even a) (eb : Even b) (ec : Even c) :
    3 * sigma 1 (p^a*q^b*r^c) + 1 ≠ 4 * (p^a*q^b*r^c) := by
  have pq : Nat.Coprime (p^a) (q^b) :=
    (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left a).pow_right b
  have pr : Nat.Coprime (p^a) (r^c) :=
    (((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).pow_left a).pow_right c
  have qr : Nat.Coprime (q^b) (r^c) :=
    (((Nat.coprime_primes hq hr).mpr hqr.ne).pow_left b).pow_right c
  rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),
    isMultiplicative_sigma.map_mul_of_coprime pq]
  intro eqn
  have cases : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_contra! h
    have hi : p ≤ 10 := by omega
    interval_cases p <;> first | omega | norm_num at hp
  rcases cases with h | h | h
  · subst p
    exact five hq hr hpq hqr ha hb hc ea eb eqn
  · subst p
    exact seven hq hr hpq hqr ha hb hc ea eb ec eqn
  · have hq13 : 13 ≤ q := by
      by_contra! hlow
      have eq : q = 12 := by omega
      rw [eq] at hq
      norm_num at hq
    exact deficient (x := p^a) (y := q^b) (r := r) (e := c) eqn
      (limit hp (by omega) 11 (by decide) h) (limit hq (by omega) 13 (by decide) hq13)
      hr (by omega) 13 (by decide) (by omega) (by decide)

private lemma ordered {s : Finset ℕ} (hc : s.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ s = {p,q,r} := by
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image id (card_pos.mp (by omega))
  have he : (s.erase p).card = 2 := by rw [card_erase_of_mem hp, hc]
  obtain ⟨q,r,hne,hqr⟩ := card_eq_two.mp he
  have least {x : ℕ} (h : x ∈ s.erase p) : p < x :=
    lt_of_le_of_ne (hmin x (mem_erase.mp h).2) (mem_erase.mp h).1.symm
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨p,q,r,least (by rw [hqr]; simp),h,?_⟩
    rw [← hqr, insert_erase hp]
  · refine ⟨p,r,q,least (by rw [hqr]; simp),h,?_⟩
    rw [pair_comm r q, ← hqr, insert_erase hp]

end ThreeBases

open ThreeBases ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro b _ hb hmin hcard _
  have hb0 : b ≠ 0 := by omega
  have hs : (b*b).primeFactors = b.primeFactors := by
    rw [Nat.primeFactors_mul hb0 hb0, Finset.union_idempotent]
  rw [hs] at hcard
  obtain ⟨p,q,r,hpq,hqr,hpf⟩ := ordered hcard
  have info {x : ℕ} (h : x ∈ b.primeFactors) : x.Prime ∧ 0 < b.factorization x := by
    have hx := Nat.prime_of_mem_primeFactors h
    exact ⟨hx, hx.factorization_pos_of_dvd hb0 (Nat.dvd_of_mem_primeFactors h)⟩
  have pm : p ∈ b.primeFactors := by rw [hpf]; simp
  obtain ⟨hp, ep⟩ := info pm
  obtain ⟨hq, eq⟩ := info (x := q) (by rw [hpf]; simp)
  obtain ⟨hr, er⟩ := info (x := r) (by rw [hpf]; simp)
  have hp3 : 3 < p := hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le
    (Nat.dvd_of_mem_primeFactors (by rwa [hs])))
  have factor := Nat.prod_primeFactors_pow_factorization hb0
  rw [hpf, Finset.prod_insert (by simp [hpq.ne, (hpq.trans hqr).ne]), Finset.prod_pair hqr.ne] at factor
  have full : b*b = p^(2*b.factorization p)*q^(2*b.factorization q)*r^(2*b.factorization r) := by
    calc
      _ = (p^b.factorization p * (q^b.factorization q * r^b.factorization r))^2 := by
        rw [sq]; exact congrArg (fun z => z*z) factor
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
  rw [full]
  exact triple hp hq hr hp3 hpq hqr (by omega) (by omega) (by omega)
    (even_two_mul _) (even_two_mul _) (even_two_mul _)
