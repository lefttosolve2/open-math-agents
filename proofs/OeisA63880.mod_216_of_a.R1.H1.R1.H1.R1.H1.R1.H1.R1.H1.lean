import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Proof of step OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1:
-- no odd m with sigma m = 2 * usigma m has exactly four primes of exponent above 1 in the
-- tight form  m = q^3 * r^(even) * s^(8b+3) * t^(4c+5) * (squarefree part).
-- The quotient sigma m / usigma m is  rho(q,3) * rho(r,2a) * rho(s,8b+3) * rho(t,4c+5)  with
--   rho(p,e) = (p^(e+1) - 1) / ((p - 1) * (p^e + 1)),
-- which grows with e and stays below p / (p - 1); the primes of exponent 1 contribute 1.
-- So the claim is that this product of four factors is never 2. That is a finite size search,
-- done here by a small search procedure `chk` on natural numbers which the kernel runs
-- (`decide +kernel`), together with a proof that a successful run excludes the value 2.
-- A search state fixes some of the four primes (the others are only known to be at least `P`),
-- a lower bound for every exponent, and a flag saying that an exponent is known exactly.
-- A state is closed when the lower bound of the product is above 2 or the upper bound is
-- below 2. Otherwise one of three moves is made, each of which is sound whatever the choice:
--   cut i : the exponent of slot i is exactly its lower bound, or it is larger;
--   step  : the bound `P` is taken by one of the open slots, or by none of them;
--   hop x : every open prime is above x, because an open prime at most x would already
--           push the product above 2 (using rho(p,e) >= (p+2)/(p+1) >= (x+2)/(x+1)).
-- Credit: splitUnitary, unitarySum, peel, peel2, usigma_squarefree, sig, R_pos, R_le, R_mono
-- are copied from the reduction OeisA63880.mod_216_of_a.R1.H1.R1.H1.R1.H1.R1.H1.R1 (where they
-- are private); the peeling of the four prime powers follows three_only of that reduction.

namespace FourTight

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

-- The quotient of a prime power

private def R (p e : ℕ) : ℚ := ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1))

private theorem hR : ∀ p e : ℕ, R p e = ((p:ℚ) * (p:ℚ)^e - 1) / (((p:ℚ) - 1) * ((p:ℚ)^e + 1)) :=
  fun _ _ => rfl

private def Rn (p e : ℕ) : ℕ := p * p^e - 1
private def Rd (p e : ℕ) : ℕ := (p - 1) * (p^e + 1)

private theorem R_cast {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : R p e * (Rd p e : ℚ) = (Rn p e : ℚ) := by
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast hp
  have h1 : 1 ≤ p * p^e := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h3 : (p:ℚ) - 1 ≠ 0 := by linarith
  have h4 : (p:ℚ)^e + 1 ≠ 0 := by positivity
  unfold R Rn Rd
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  field_simp

/-- The upper bound `P / (P - 1)` in multiplied form. -/
private theorem R_le' {P p : ℕ} (hP : 2 ≤ P) (h : P ≤ p) (e : ℕ) :
    R p e * ((P - 1 : ℕ) : ℚ) ≤ (P : ℚ) := by
  have h2 : (2:ℚ) ≤ P := by exact_mod_cast hP
  have := R_le hR hP h e
  rw [le_div_iff₀ (by linarith)] at this
  rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
  exact this

/-- The lower bound `(x + 2) / (x + 1)` for a prime `p ≤ x`, in multiplied form. -/
private theorem R_ge {p x e : ℕ} (hp : 2 ≤ p) (hx : p ≤ x) (he : 2 ≤ e) :
    (x:ℚ) + 2 ≤ R p e * ((x:ℚ) + 1) := by
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hpx : (p:ℚ) ≤ x := by exact_mod_cast hx
  have hm := R_mono hR hp 2 e he
  have hx1 : (0:ℚ) < (x:ℚ) + 1 := by linarith
  have h0 : (x:ℚ) + 2 ≤ R p 2 * ((x:ℚ) + 1) := by
    have hd : (0:ℚ) < ((p:ℚ) - 1) * ((p:ℚ)^2 + 1) := by
      apply mul_pos
      · linarith
      · positivity
    rw [hR, div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ (p:ℚ) - 1)
      (add_nonneg (mul_nonneg (by linarith : (0:ℚ) ≤ (p:ℚ)) (sub_nonneg.2 hpx))
        (by linarith : (0:ℚ) ≤ (p:ℚ) - 1))]
  exact h0.trans (mul_le_mul_of_nonneg_right hm hx1.le)

private theorem R_one {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e) : 1 ≤ R p e := by
  have h := R_ge hp le_rfl he
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast hp
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

-- The search procedure

private structure St where
  pr : ℕ → ℕ
  c : ℕ → ℕ
  ex : ℕ → Bool
  P : ℕ

private def upd {α : Type} (f : ℕ → α) (i : ℕ) (v : α) : ℕ → α := fun x => if x = i then v else f x

private def E (i c : ℕ) : ℕ :=
  if i = 0 then 3 else if i = 1 then 2 + 2 * c else if i = 2 then 3 + 8 * c else 5 + 4 * c

private def lnf (st : St) (i : ℕ) : ℕ := if st.pr i = 0 then 1 else Rn (st.pr i) (E i (st.c i))
private def ldf (st : St) (i : ℕ) : ℕ := if st.pr i = 0 then 1 else Rd (st.pr i) (E i (st.c i))
private def unf (st : St) (i : ℕ) : ℕ :=
  if st.pr i = 0 then st.P else if st.ex i = true then Rn (st.pr i) (E i (st.c i)) else st.pr i
private def udf (st : St) (i : ℕ) : ℕ :=
  if st.pr i = 0 then st.P - 1 else if st.ex i = true then Rd (st.pr i) (E i (st.c i))
  else st.pr i - 1

private def p4 (f : ℕ → ℕ) : ℕ := f 0 * f 1 * f 2 * f 3

private def leaf (st : St) : Bool :=
  decide (2 * p4 (ldf st) < p4 (lnf st)) ||
    (decide (2 ≤ st.P) && decide (p4 (unf st) < 2 * p4 (udf st)))

private inductive Act where
  | cut (i : ℕ)
  | step
  | hop (x : ℕ)

private def key (st : St) (i : ℕ) : ℕ :=
  if st.pr i = 0 then 0 else if st.ex i = true then 0 else st.pr i ^ E i (st.c i)

private def pick (st : St) (a b : ℕ) : ℕ :=
  if key st b = 0 then a else if key st a = 0 then b else if key st b < key st a then b else a

private def best (st : St) : ℕ := pick st (pick st (pick st 0 1) 2) 3

private def nfix (st : St) : ℕ :=
  (if st.pr 0 = 0 then 0 else 1) + (if st.pr 1 = 0 then 0 else 1) +
    (if st.pr 2 = 0 then 0 else 1) + (if st.pr 3 = 0 then 0 else 1)

private def u3n (st : St) (i : ℕ) : ℕ := if st.pr i = 0 then 1 else unf st i
private def u3d (st : St) (i : ℕ) : ℕ := if st.pr i = 0 then 1 else udf st i

/-- The choice of the next move. Any choice is sound, so nothing is proved about this one. -/
private def act (st : St) : Act :=
  if nfix st = 4 then Act.cut (best st)
  else if nfix st = 3 then
    if 2 * p4 (u3d st) ≤ p4 (u3n st) then Act.cut (best st)
    else if 2 * p4 (u3d st) / (2 * p4 (u3d st) - p4 (u3n st)) + 1 ≤ st.P + 4 then Act.step
    else if 2 * p4 (ldf st) * (2 * p4 (u3d st) / (2 * p4 (u3d st) - p4 (u3n st)) + 1 - 3) <
        p4 (lnf st) * (2 * p4 (u3d st) / (2 * p4 (u3d st) - p4 (u3n st)) + 1 - 2) then
      Act.hop (2 * p4 (u3d st) / (2 * p4 (u3d st) - p4 (u3n st)) + 1 - 4)
    else if key st (best st) = 0 then Act.step else Act.cut (best st)
  else Act.step

private def sieve (P : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13].any fun d => decide (d < P) && decide (P % d = 0)

private def run (f : St → Bool) (st : St) : Act → Bool
  | Act.cut i =>
    f { st with ex := upd st.ex i true } && f { st with c := upd st.c i (st.c i + 1) }
  | Act.step =>
    (sieve st.P || (List.range 4).all fun i =>
      decide (st.pr i ≠ 0) || f { st with pr := upd st.pr i st.P, P := st.P + 1 }) &&
    f { st with P := st.P + 1 }
  | Act.hop x =>
    decide (2 * p4 (ldf st) * (x + 1) < p4 (lnf st) * (x + 2)) && f { st with P := x + 1 }

private def chk : ℕ → St → Bool
  | 0, _ => false
  | n+1, st => leaf st || run (chk n) st (act st)

private def init : St := ⟨fun _ => 0, fun _ => 0, fun i => decide (i = 0), 3⟩

private theorem run_ok : chk 64 init = true := by decide +kernel

-- Soundness

private def T (p j : ℕ → ℕ) (k : ℕ) : ℚ := R (p k) (E k (j k))

private def Good (p : ℕ → ℕ) : Prop :=
  (∀ i < 4, (p i).Prime ∧ 3 ≤ p i) ∧ ∀ i < 4, ∀ k < 4, i ≠ k → p i ≠ p k

private def Match (st : St) (p j : ℕ → ℕ) : Prop :=
  ∀ i < 4, (st.pr i ≠ 0 → p i = st.pr i) ∧ (st.pr i = 0 → st.P ≤ p i) ∧ st.c i ≤ j i ∧
    (st.ex i = true → j i = st.c i)

private theorem E_two (i c : ℕ) : 2 ≤ E i c := by
  unfold E
  split_ifs <;> omega

private theorem E_mono (i : ℕ) {c d : ℕ} (h : c ≤ d) : E i c ≤ E i d := by
  unfold E
  split_ifs <;> omega

private theorem prod4_le {f g : ℕ → ℚ} (h0 : ∀ k < 4, 0 ≤ f k) (h : ∀ k < 4, f k ≤ g k) :
    f 0 * f 1 * f 2 * f 3 ≤ g 0 * g 1 * g 2 * g 3 := by
  have a0 := h0 0 (by norm_num)
  have a1 := h0 1 (by norm_num)
  have a2 := h0 2 (by norm_num)
  have a3 := h0 3 (by norm_num)
  have b0 := h 0 (by norm_num)
  have b1 := h 1 (by norm_num)
  have b2 := h 2 (by norm_num)
  have b3 := h 3 (by norm_num)
  have c1 : f 0 * f 1 ≤ g 0 * g 1 := mul_le_mul b0 b1 a1 (a0.trans b0)
  have c2 : f 0 * f 1 * f 2 ≤ g 0 * g 1 * g 2 :=
    mul_le_mul c1 b2 a2 ((mul_nonneg a0 a1).trans c1)
  exact mul_le_mul c2 b3 a3 ((mul_nonneg (mul_nonneg a0 a1) a2).trans c2)

private theorem prod4_scale {f g : ℕ → ℚ} {a b : ℚ} {i : ℕ} (hi : i < 4)
    (h0 : ∀ k < 4, 0 ≤ f k) (ha : 0 ≤ a) (h : ∀ k < 4, k ≠ i → f k ≤ g k)
    (hs : f i * a ≤ g i * b) :
    f 0 * f 1 * f 2 * f 3 * a ≤ g 0 * g 1 * g 2 * g 3 * b := by
  have key := prod4_le (f := fun k => if k = i then f k * a else f k)
    (g := fun k => if k = i then g k * b else g k)
    (fun k hk => by
      split_ifs
      · exact mul_nonneg (h0 k hk) ha
      · exact h0 k hk)
    (fun k hk => by
      split_ifs with e
      · rw [e]
        exact hs
      · exact h k hk e)
  interval_cases i <;> simp at key <;> linarith [key]

private theorem T_pos {p : ℕ → ℕ} (j : ℕ → ℕ) (hg : Good p) {k : ℕ} (hk : k < 4) :
    0 < T p j k :=
  R_pos hR (by have := (hg.1 k hk).2; omega) _

private theorem slot_lo {st : St} {p j : ℕ → ℕ} (hg : Good p) (hm : Match st p j) {k : ℕ}
    (hk : k < 4) : (lnf st k : ℚ) ≤ T p j k * (ldf st k : ℚ) := by
  obtain ⟨h1, -, h3, -⟩ := hm k hk
  have hp : 2 ≤ p k := by have := (hg.1 k hk).2; omega
  unfold lnf ldf T
  by_cases h : st.pr k = 0
  · rw [if_pos h, if_pos h, Nat.cast_one, mul_one]
    exact R_one hp (E_two k (j k))
  · rw [if_neg h, if_neg h, ← h1 h, ← R_cast hp]
    exact mul_le_mul_of_nonneg_right (R_mono hR hp _ _ (E_mono k h3)) (Nat.cast_nonneg _)

private theorem slot_hi {st : St} {p j : ℕ → ℕ} (hg : Good p) (hm : Match st p j)
    (hP : 2 ≤ st.P) {k : ℕ} (hk : k < 4) : T p j k * (udf st k : ℚ) ≤ (unf st k : ℚ) := by
  obtain ⟨h1, h2, -, h4⟩ := hm k hk
  have hp : 2 ≤ p k := by have := (hg.1 k hk).2; omega
  unfold unf udf T
  by_cases h : st.pr k = 0
  · rw [if_pos h, if_pos h]
    exact R_le' hP (h2 h) _
  · rw [if_neg h, if_neg h]
    by_cases hx : st.ex k = true
    · rw [if_pos hx, if_pos hx, ← h1 h, h4 hx]
      exact (R_cast hp _).le
    · rw [if_neg hx, if_neg hx, ← h1 h]
      exact R_le' hp le_rfl _

private theorem leaf_sound {st : St} {p j : ℕ → ℕ} (hg : Good p) (hm : Match st p j)
    (h : leaf st = true) : T p j 0 * T p j 1 * T p j 2 * T p j 3 ≠ 2 := by
  intro hF
  simp only [leaf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hP, h⟩
  · have key : (lnf st 0 : ℚ) * lnf st 1 * lnf st 2 * lnf st 3 ≤
        T p j 0 * ldf st 0 * (T p j 1 * ldf st 1) * (T p j 2 * ldf st 2) * (T p j 3 * ldf st 3) :=
      prod4_le (f := fun k => (lnf st k : ℚ)) (g := fun k => T p j k * (ldf st k : ℚ))
        (fun k _ => Nat.cast_nonneg _) (fun k hk => slot_lo hg hm hk)
    have e : ((p4 (lnf st) : ℕ) : ℚ) ≤ ((2 * p4 (ldf st) : ℕ) : ℚ) := by
      unfold p4
      push_cast
      rw [← hF]
      linarith [key]
    have e' : p4 (lnf st) ≤ 2 * p4 (ldf st) := by exact_mod_cast e
    omega
  · have key : T p j 0 * udf st 0 * (T p j 1 * udf st 1) * (T p j 2 * udf st 2) *
        (T p j 3 * udf st 3) ≤ (unf st 0 : ℚ) * unf st 1 * unf st 2 * unf st 3 :=
      prod4_le (f := fun k => T p j k * (udf st k : ℚ)) (g := fun k => (unf st k : ℚ))
        (fun k hk => mul_nonneg (T_pos j hg hk).le (Nat.cast_nonneg _))
        (fun k hk => slot_hi hg hm hP hk)
    have e : ((2 * p4 (udf st) : ℕ) : ℚ) ≤ ((p4 (unf st) : ℕ) : ℚ) := by
      unfold p4
      push_cast
      rw [← hF]
      linarith [key]
    have e' : 2 * p4 (udf st) ≤ p4 (unf st) := by exact_mod_cast e
    omega

private theorem sieve_sound {P : ℕ} (h : sieve P = true) : ¬ P.Prime := by
  intro hp
  obtain ⟨d, hd, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h2.2) with h1 | h1 <;> omega

private theorem run_sound {f : St → Bool} {p j : ℕ → ℕ} (hg : Good p)
    (ih : ∀ st : St, f st = true → Match st p j → T p j 0 * T p j 1 * T p j 2 * T p j 3 ≠ 2)
    (st : St) (a : Act) (h : run f st a = true) (hm : Match st p j) :
    T p j 0 * T p j 1 * T p j 2 * T p j 3 ≠ 2 := by
  cases a with
  | cut i =>
    simp only [run, Bool.and_eq_true] at h
    by_cases hj : j i = st.c i
    · refine ih _ h.1 (fun k hk => ?_)
      obtain ⟨h1, h2, h3, h4⟩ := hm k hk
      refine ⟨h1, h2, h3, fun hx => ?_⟩
      by_cases hki : k = i
      · rw [hki]
        exact hj
      · apply h4
        simpa [upd, hki] using hx
    · refine ih _ h.2 (fun k hk => ?_)
      obtain ⟨h1, h2, h3, h4⟩ := hm k hk
      by_cases hki : k = i
      · subst hki
        refine ⟨h1, h2, ?_, fun hx => absurd (h4 hx) hj⟩
        have : st.c k + 1 ≤ j k := by omega
        simpa [upd] using this
      · refine ⟨h1, h2, ?_, fun hx => ?_⟩
        · simpa [upd, hki] using h3
        · simpa [upd, hki] using h4 hx
  | step =>
    simp only [run, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hex : ∃ i, i < 4 ∧ st.pr i = 0 ∧ p i = st.P
    · obtain ⟨i, hi, hpi, hP⟩ := hex
      have hprime : st.P.Prime := hP ▸ (hg.1 i hi).1
      have h3P : 3 ≤ st.P := hP ▸ (hg.1 i hi).2
      rcases h1 with h1 | h1
      · exact absurd hprime (sieve_sound h1)
      · have hf := List.all_eq_true.1 h1 i (List.mem_range.2 hi)
        simp only [hpi, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at hf
        refine ih _ hf (fun k hk => ?_)
        obtain ⟨m1, m2, m3, m4⟩ := hm k hk
        by_cases hki : k = i
        · subst hki
          refine ⟨fun _ => ?_, fun h0 => ?_, m3, m4⟩
          · simpa [upd] using hP
          · have : st.P = 0 := by simpa [upd] using h0
            omega
        · have hne := hg.2 k hk i hi hki
          refine ⟨fun h0 => ?_, fun h0 => ?_, m3, m4⟩
          · have h0' : st.pr k ≠ 0 := by simpa [upd, hki] using h0
            simpa [upd, hki] using m1 h0'
          · have h0' : st.pr k = 0 := by simpa [upd, hki] using h0
            have := m2 h0'
            show st.P + 1 ≤ p k
            omega
    · refine ih _ h2 (fun k hk => ?_)
      obtain ⟨m1, m2, m3, m4⟩ := hm k hk
      refine ⟨m1, fun h0 => ?_, m3, m4⟩
      have := m2 h0
      have hne : p k ≠ st.P := fun e => hex ⟨k, hk, h0, e⟩
      show st.P + 1 ≤ p k
      omega
  | hop x =>
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hf⟩ := h
    by_cases hex : ∃ i, i < 4 ∧ st.pr i = 0 ∧ p i ≤ x
    · obtain ⟨i, hi, hpi, hix⟩ := hex
      intro hF
      have hp : 2 ≤ p i := by have := (hg.1 i hi).2; omega
      have hs : (lnf st i : ℚ) * ((x:ℚ) + 2) ≤ T p j i * (ldf st i : ℚ) * ((x:ℚ) + 1) := by
        unfold lnf ldf T
        rw [if_pos hpi, if_pos hpi, Nat.cast_one, one_mul, mul_one]
        exact R_ge hp hix (E_two i (j i))
      have key : (lnf st 0 : ℚ) * lnf st 1 * lnf st 2 * lnf st 3 * ((x:ℚ) + 2) ≤
          T p j 0 * ldf st 0 * (T p j 1 * ldf st 1) * (T p j 2 * ldf st 2) *
            (T p j 3 * ldf st 3) * ((x:ℚ) + 1) :=
        prod4_scale (f := fun k => (lnf st k : ℚ)) (g := fun k => T p j k * (ldf st k : ℚ)) hi
          (fun k _ => Nat.cast_nonneg _) (by positivity) (fun k hk _ => slot_lo hg hm hk) hs
      have key2 : T p j 0 * ldf st 0 * (T p j 1 * ldf st 1) * (T p j 2 * ldf st 2) *
          (T p j 3 * ldf st 3) * ((x:ℚ) + 1) = T p j 0 * T p j 1 * T p j 2 * T p j 3 *
            ((ldf st 0 : ℚ) * ldf st 1 * ldf st 2 * ldf st 3 * ((x:ℚ) + 1)) := by ring
      rw [key2, hF] at key
      have e : ((p4 (lnf st) * (x + 2) : ℕ) : ℚ) ≤ ((2 * p4 (ldf st) * (x + 1) : ℕ) : ℚ) := by
        unfold p4
        push_cast
        linarith [key]
      have e' : p4 (lnf st) * (x + 2) ≤ 2 * p4 (ldf st) * (x + 1) := by exact_mod_cast e
      omega
    · refine ih _ hf (fun k hk => ?_)
      obtain ⟨m1, m2, m3, m4⟩ := hm k hk
      refine ⟨m1, fun h0 => ?_, m3, m4⟩
      have hlt : ¬ p k ≤ x := fun e => hex ⟨k, hk, h0, e⟩
      show x + 1 ≤ p k
      omega

private theorem chk_sound {p j : ℕ → ℕ} (hg : Good p) :
    ∀ (n : ℕ) (st : St), chk n st = true → Match st p j →
      T p j 0 * T p j 1 * T p j 2 * T p j 3 ≠ 2 := by
  intro n
  induction n with
  | zero =>
    intro st h
    exact absurd h (by simp [chk])
  | succ n ih =>
    intro st h hm
    have h' : (leaf st || run (chk n) st (act st)) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact leaf_sound hg hm h'
    · exact run_sound hg ih st _ h' hm

-- The four prime powers

private def sel (a b c d : ℕ) : ℕ → ℕ :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Four different odd primes with exponents `3`, `2 + 2a`, `3 + 8b`, `5 + 4c` never give the
quotient 2. -/
private theorem four_powers {q r s t a b c : ℕ} (pq : q.Prime ∧ 3 ≤ q) (prr : r.Prime ∧ 3 ≤ r)
    (ps : s.Prime ∧ 3 ≤ s) (pt : t.Prime ∧ 3 ≤ t) (hqr : q ≠ r) (hqs : q ≠ s) (hqt : q ≠ t)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    R q 3 * R r (2 + 2 * a) * R s (3 + 8 * b) * R t (5 + 4 * c) ≠ 2 := by
  have hg : Good (sel q r s t) := by
    refine ⟨fun i hi => ?_, fun i hi k hk hik => ?_⟩
    · interval_cases i
      · simpa [sel] using pq
      · simpa [sel] using prr
      · simpa [sel] using ps
      · simpa [sel] using pt
    · interval_cases i <;> interval_cases k <;>
        first
        | exact absurd rfl hik
        | simp [sel, hqr, hqs, hqt, hrs, hrt, hst, hqr.symm, hqs.symm, hqt.symm, hrs.symm,
            hrt.symm, hst.symm]
  have hm : Match init (sel q r s t) (sel 0 a b c) := by
    intro k hk
    refine ⟨fun h => absurd rfl h, fun _ => (hg.1 k hk).2, Nat.zero_le _, fun h => ?_⟩
    have hk0 : k = 0 := by simpa [init] using h
    subst hk0
    rfl
  have h := chk_sound hg 64 init run_ok hm
  simpa [T, sel, E] using h

private theorem final : OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m q r s t ho hq hr hrm her hsq hs ht4 ht5 hrest hA
  have hm : m ≠ 0 := hA.1.ne'
  obtain ⟨a, ha⟩ := her
  have her1 := hr.factorization_pos_of_dvd hm hrm
  have pr : ∀ x : ℕ, 2 ≤ m.factorization x → x.Prime ∧ 3 ≤ x := by
    intro x hx
    have hp : x.Prime := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_prime m h] at hx
      omega
    have hodd : x % 2 = 1 :=
      Nat.odd_iff.1 (ho.of_dvd_nat (Nat.dvd_of_factorization_pos (by omega)))
    have := hp.two_le
    exact ⟨hp, by omega⟩
  have pq := pr q (by omega)
  have prr := pr r (by omega)
  have ps := pr s (by omega)
  have pt := pr t (by omega)
  have hqr : q ≠ r := by
    rintro rfl
    omega
  have hqt : q ≠ t := by
    rintro rfl
    omega
  have hsr : s ≠ r := by
    rintro rfl
    omega
  have hrt : r ≠ t := by
    rintro rfl
    omega
  have hst : s ≠ t := by
    rintro rfl
    omega
  obtain ⟨n1, hn1, f1, a1, b1⟩ := peel2 hm pq.1 (by omega)
  have e1 : n1.factorization r = m.factorization r := by rw [f1, Finsupp.erase_ne hqr.symm]
  obtain ⟨n2, hn2, f2, a2, b2⟩ := peel2 hn1 prr.1 (by omega)
  rw [e1] at a2 b2
  have e2 : n2.factorization s = m.factorization s := by
    rw [f2, Finsupp.erase_ne hsr, f1, Finsupp.erase_ne hsq]
  obtain ⟨n3, hn3, f3, a3, b3⟩ := peel2 hn2 ps.1 (by omega)
  rw [e2] at a3 b3
  have e3 : n3.factorization t = m.factorization t := by
    rw [f3, Finsupp.erase_ne hst.symm, f2, Finsupp.erase_ne hrt.symm, f1,
      Finsupp.erase_ne hqt.symm]
  obtain ⟨n4, hn4, f4, a4, b4⟩ := peel2 hn3 pt.1 (by omega)
  rw [e3] at a4 b4
  have sq : Squarefree n4 := by
    rw [Nat.squarefree_iff_factorization_le_one hn4]
    intro p
    rw [f4, f3, f2, f1]
    by_cases h4 : p = t
    · subst h4
      rw [Finsupp.erase_same]
      exact Nat.zero_le _
    by_cases h3 : p = s
    · subst h3
      rw [Finsupp.erase_ne h4, Finsupp.erase_same]
      exact Nat.zero_le _
    by_cases h2 : p = r
    · subst h2
      rw [Finsupp.erase_ne h4, Finsupp.erase_ne h3, Finsupp.erase_same]
      exact Nat.zero_le _
    by_cases h1 : p = q
    · subst h1
      rw [Finsupp.erase_ne h4, Finsupp.erase_ne h3, Finsupp.erase_ne h2, Finsupp.erase_same]
      exact Nat.zero_le _
    rw [Finsupp.erase_ne h4, Finsupp.erase_ne h3, Finsupp.erase_ne h2, Finsupp.erase_ne h1]
    by_cases h0 : m.factorization p = 0
    · omega
    · have hp : p.Prime := by
        by_contra h
        exact h0 (Nat.factorization_eq_zero_of_not_prime m h)
      exact (hrest p hp (Nat.dvd_of_factorization_pos h0) h1 h2 h3 h4).le
  have h := hA.2
  rw [a1, b1, a2, b2, a3, b3, a4, b4, usigma_squarefree sq] at h
  have h' : σ 1 (q^m.factorization q) * σ 1 (r^m.factorization r) * σ 1 (s^m.factorization s) *
      σ 1 (t^m.factorization t) = 2 * ((q^m.factorization q + 1) * (r^m.factorization r + 1) *
        (s^m.factorization s + 1) * (t^m.factorization t + 1)) :=
    Nat.eq_of_mul_eq_mul_right (ArithmeticFunction.sigma_pos 1 n4 hn4) (by linear_combination h)
  have h'' : ((σ 1 (q^m.factorization q) : ℕ) : ℚ) * ((σ 1 (r^m.factorization r) : ℕ) : ℚ) *
      ((σ 1 (s^m.factorization s) : ℕ) : ℚ) * ((σ 1 (t^m.factorization t) : ℕ) : ℚ) =
      2 * ((((q:ℚ)^m.factorization q + 1) * ((r:ℚ)^m.factorization r + 1) *
        ((s:ℚ)^m.factorization s + 1) * ((t:ℚ)^m.factorization t + 1))) := by exact_mod_cast h'
  rw [sig hR pq.1, sig hR prr.1, sig hR ps.1, sig hR pt.1] at h''
  have hU : ((q:ℚ)^m.factorization q + 1) * ((r:ℚ)^m.factorization r + 1) *
      ((s:ℚ)^m.factorization s + 1) * ((t:ℚ)^m.factorization t + 1) ≠ 0 := by positivity
  have hfour := four_powers (a := a - 1) (b := m.factorization s / 8)
    (c := (m.factorization t - 5) / 4) pq prr ps pt hqr hsq.symm hqt hsr.symm hrt hst
  have x1 : 2 + 2 * (a - 1) = m.factorization r := by omega
  have x2 : 3 + 8 * (m.factorization s / 8) = m.factorization s := by omega
  have x3 : 5 + 4 * ((m.factorization t - 5) / 4) = m.factorization t := by omega
  rw [x1, x2, x3, ← hq] at hfour
  apply hfour
  apply mul_right_cancel₀ hU
  linear_combination h''

end FourTight

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  FourTight.final
